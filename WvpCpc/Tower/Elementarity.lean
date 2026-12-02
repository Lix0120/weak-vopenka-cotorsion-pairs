import WvpCpc.Tower.SetTerms

namespace Cotorsion.InverseSystem.Material
open FirstOrder Set Wilson
universe u
noncomputable section
variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

private def allSetsEquiv : (Set.univ : Set ZFSet.{u}) ≃[setLanguage] ZFSet.{u} where
  toEquiv := Equiv.Set.univ _
  map_fun' f := nomatch f
  map_rel' r := by cases r; intro; rfl

abbrev J (x : ZFSet.{u}) := (w.j x).val

private def elem : (Set.univ : Set ZFSet.{u}) ↪ₑ[setLanguage] w.M :=
  w.j.comp allSetsEquiv.toElementaryEmbedding

theorem trans_univ : Transitive (Set.univ : Set ZFSet.{u}) := fun _ _ => Set.mem_univ _

private def totalFormula (op : ∀ {A : Type}, A → A → A → Fml A) : Fml Empty :=
  allSets fun _ a => allSets fun j b => exSets fun k y => op y (k (j a)) (k b)

private theorem realize_total (W : Set ZFSet.{u}) (op : ∀ {A : Type}, A → A → A → Fml A)
    (g : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (ho : ∀ {A : Type} (ρ : A → W) (y a b : A), (op y a b).Realize ρ ↔ (ρ y).val = g (ρ a).val (ρ b).val)
    (v : Empty → W) :
    (totalFormula op).Realize v ↔ ∀ (a b : W), g a.val b.val ∈ W := by
  simp only [totalFormula,realize_allSets,realize_exSets,ho,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun h a b => let ⟨c,hc⟩ := h a b; hc ▸ c.prop, fun h a b => ⟨⟨_,h a b⟩,rfl⟩⟩

theorem closed_model : Closed w.M := by
  have aux (op : ∀ {A : Type}, A → A → A → Fml A) (g : ZFSet → ZFSet → ZFSet)
      (ho : ∀ {W : Set ZFSet} (ht : Transitive W) {A : Type} (ρ : A → W) (y a b : A),
        (op y a b).Realize ρ ↔ (ρ y).val = g (ρ a).val (ρ b).val) :
      ∀ (a b : w.M), g a.val b.val ∈ w.M := by
    let v : Empty → (Set.univ : Set ZFSet.{u}) := Empty.elim
    apply (realize_total _ op g (ho (W := w.M) (fun hy hx => w.transitive hy hx)) (elem w ∘ v)).mp
    apply ((elem w).map_formula _ v).mpr
    exact (realize_total _ op g (ho trans_univ) _).mpr fun _ _ => trivial
  exact ⟨fun hy hx => w.transitive hy hx,fun {_ _} hx hy => aux isPair ZFSet.pair (fun h => realize_isPair h) ⟨_,hx⟩ ⟨_,hy⟩,
    fun {_ _} hf hx => aux isValue app (fun h => realize_isValue h) ⟨_,hf⟩ ⟨_,hx⟩⟩

theorem closed_univ : Closed (Set.univ : Set ZFSet.{u}) :=
  ⟨trans_univ,fun {_ _} _ _ => trivial, fun {_ _} _ _ => trivial⟩

inductive Law (A : Type) where
  | eq (a b : Expr A)
  | mem (a b : Expr A)
  | and (p q : Law A)
  | iff (p q : Law A)
  | ex (k : A) (a : Expr A) (p : Law A)
  | or (p q : Law A)
  | imp (p q : Law A)
  | all (k : A) (a : Expr A) (p : Law A)

namespace Law
variable {A : Type} [DecidableEq A]

def holds : Law A → (A → ZFSet.{u}) → Prop
  | .eq a b, v => a.eval v = b.eval v
  | .mem a b, v => a.eval v ∈ b.eval v
  | .and p q, v => p.holds v ∧ q.holds v
  | .iff p q, v => p.holds v ↔ q.holds v
  | .ex k a p, v => ∃ x ∈ a.eval v, p.holds (Function.update v k x)
  | .or p q, v => p.holds v ∨ q.holds v
  | .imp p q, v => p.holds v → q.holds v
  | .all k a p, v => ∀ x ∈ a.eval v, p.holds (Function.update v k x)

private def atom {B : Type} (r : ∀ {D : Type}, D → D → Fml D) (a b : Expr A) (ρ : A → B) :=
  exSets fun i x => exSets fun j y => a.formula (j ∘ i ∘ ρ) (j x) ⊓ b.formula (j ∘ i ∘ ρ) y ⊓ r (j x) y

def formula : Law A → ∀ {B : Type}, (A → B) → Fml B
  | .eq a b, _, ρ => atom isEq a b ρ
  | .mem a b, _, ρ => atom isMem a b ρ
  | .and p q, _, ρ => p.formula ρ ⊓ q.formula ρ
  | .iff p q, _, ρ => (p.formula ρ).iff (q.formula ρ)
  | .ex k a p, _, ρ => exSets fun i d => a.formula (i ∘ ρ) d ⊓
      exIn d fun j x => p.formula (Function.update (j ∘ i ∘ ρ) k x)
  | .or p q, _, ρ => p.formula ρ ⊔ q.formula ρ
  | .imp p q, _, ρ => (p.formula ρ).imp (q.formula ρ)
  | .all k a p, _, ρ => exSets fun i d => a.formula (i ∘ ρ) d ⊓
      allIn d fun j x => p.formula (Function.update (j ∘ i ∘ ρ) k x)

theorem realize {W : Set ZFSet.{u}} (c : Closed W) (p : Law A) {B : Type} (ρ : A → B) (v : B → W) :
    (p.formula ρ).Realize v ↔ p.holds (Subtype.val ∘ v ∘ ρ) := by
  induction p generalizing B with
  | eq a b =>
    simp only [formula,atom,realize_exSets,Language.Formula.realize_inf,Expr.realize_formula c,realize_isEq]
    change (∃ x y : W, (x.val = a.eval (Subtype.val ∘ v ∘ ρ) ∧ y.val = b.eval (Subtype.val ∘ v ∘ ρ)) ∧ x.val = y.val) ↔ _
    exact ⟨fun ⟨_,_,⟨ha,hb⟩,he⟩ => ha.symm.trans (he.trans hb),
      fun h => ⟨⟨_,a.closed c (v ∘ ρ)⟩,⟨_,b.closed c (v ∘ ρ)⟩,⟨rfl,rfl⟩,h⟩⟩
  | mem a b =>
    simp only [formula,atom,realize_exSets,Language.Formula.realize_inf,Expr.realize_formula c,realize_isMem]
    change (∃ x y : W, (x.val = a.eval (Subtype.val ∘ v ∘ ρ) ∧ y.val = b.eval (Subtype.val ∘ v ∘ ρ)) ∧ x.val ∈ y.val) ↔ _
    exact ⟨fun ⟨_,_,⟨ha,hb⟩,he⟩ => by change _ ∈ _; rwa [← ha,← hb],
      fun h => ⟨⟨_,a.closed c (v ∘ ρ)⟩,⟨_,b.closed c (v ∘ ρ)⟩,⟨rfl,rfl⟩,h⟩⟩
  | and p q hp hq => simp only [formula,Language.Formula.realize_inf,hp,hq]; rfl
  | iff p q hp hq => simp only [formula,Language.Formula.realize_iff,hp,hq]; rfl
  | ex k a p hp =>
    simp only [formula,realize_exSets,Language.Formula.realize_inf,Expr.realize_formula c,realize_exIn c.trans,hp]
    simp only [← Function.comp_assoc,Function.comp_update]
    simp only [extend,Sum.elim_inr,exists_prop]
    change (∃ d : W, d.val = a.eval (Subtype.val ∘ v ∘ ρ) ∧
      ∃ x : ZFSet, ∃ _ : x ∈ d.val, p.holds (Function.update (Subtype.val ∘ v ∘ ρ) k x)) ↔ _
    exact ⟨fun ⟨_,he,x,hx,h⟩ => ⟨x,he ▸ hx,h⟩,fun ⟨x,hx,h⟩ => ⟨⟨_,a.closed c (v ∘ ρ)⟩,rfl,x,hx,h⟩⟩
  | or p q hp hq => simp only [formula,Language.Formula.realize_sup,hp,hq]; rfl
  | imp p q hp hq => simp only [formula,Language.Formula.realize_imp,hp,hq]; rfl
  | all k a p hp =>
    simp only [formula,realize_exSets,Language.Formula.realize_inf,Expr.realize_formula c,realize_allIn c.trans,hp]
    simp only [← Function.comp_assoc,Function.comp_update]
    change (∃ d : W, d.val = a.eval (Subtype.val ∘ v ∘ ρ) ∧
      ∀ x ∈ d.val, p.holds (Function.update (Subtype.val ∘ v ∘ ρ) k x)) ↔ _
    exact ⟨fun ⟨_,he,h⟩ x hx => h x (he ▸ hx),
      fun h => ⟨⟨_,a.closed c (v ∘ ρ)⟩,rfl,h⟩⟩

/-- Bounded formulas in pairing and relation evaluation are absolute for the transitive target. -/
theorem transfer (p : Law A) (v : A → ZFSet.{u}) : p.holds (J w ∘ v) ↔ p.holds v := by
  let ρ : A → (Set.univ : Set ZFSet.{u}) := fun a => ⟨v a,trivial⟩
  exact (realize (closed_model w) p id (elem w ∘ ρ)).symm.trans
    (((elem w).map_formula _ ρ).trans (realize closed_univ p id ρ))

private def forallFormula (k : A) (p : Law A) : Fml A :=
  allSets fun i x => p.formula (Function.update i k x)

private theorem realize_forallFormula {W : Set ZFSet.{u}} (c : Closed W) (k : A) (p : Law A) (v : A → W) :
    (forallFormula k p).Realize v ↔ ∀ x : W, p.holds (Function.update (Subtype.val ∘ v) k x.val) := by
  simp only [forallFormula,realize_allSets,realize c,← Function.comp_assoc,Function.comp_update]
  rfl

theorem transfer_forall (p : Law A) (k : A) (v : A → ZFSet.{u})
    (h : ∀ x : ZFSet.{u}, p.holds (Function.update v k x)) (x : w.M) :
    p.holds (Function.update (J w ∘ v) k x.val) := by
  let ρ : A → (Set.univ : Set ZFSet.{u}) := fun a => ⟨v a,trivial⟩
  have hh := ((elem w).map_formula (forallFormula k p) ρ).mpr
    ((realize_forallFormula closed_univ k p ρ).mpr (fun a => h a.val))
  exact (realize_forallFormula (closed_model w) k p _).mp hh x


end Law
end
end Cotorsion.InverseSystem.Material
