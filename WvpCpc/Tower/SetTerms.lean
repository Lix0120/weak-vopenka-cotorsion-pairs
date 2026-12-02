import WvpCpc.Tower.Material

namespace Cotorsion.InverseSystem.Material
open FirstOrder Set Wilson
universe u
noncomputable section
variable {A : Type} {W : Set ZFSet.{u}}

/-- A transitive class of sets. -/
def Transitive (W : Set ZFSet.{u}) : Prop := ∀ {x y : ZFSet.{u}}, y ∈ W → x ∈ y → x ∈ W

abbrev Fml (A : Type) := setLanguage.Formula A

def isMem (x y : A) : Fml A :=
  Language.Relations.formula₂ (L := setLanguage) MembershipSymbol.mem (.var x) (.var y)

def isEq (x y : A) : Fml A :=
  Language.Term.equal (L := setLanguage) (.var x) (.var y)

@[simp] theorem realize_isMem (ρ : A → W) (x y : A) : (isMem x y).Realize ρ ↔ (ρ x).1 ∈ (ρ y).1 := by
  rw [isMem,Language.Formula.realize_rel₂]; rfl

@[simp] theorem realize_isEq (ρ : A → W) (x y : A) : (isEq x y).Realize ρ ↔ (ρ x).1 = (ρ y).1 := by
  rw [isEq,Language.Formula.realize_equal]; exact Subtype.ext_iff

/-- A quantified variable and the inclusion of the free variables in its scope. -/
abbrev Body (A : Type) := (A → A ⊕ Unit) → A ⊕ Unit → Fml (A ⊕ Unit)

def allSets (P : Body A) : Fml A := (P Sum.inl (Sum.inr ())).iAlls Unit

def allIn (a : A) (P : Body A) : Fml A :=
  allSets (fun i x => (isMem x (i a)).imp (P i x))

def exIn (a : A) (P : Body A) : Fml A := (allIn a (fun i x => (P i x).not)).not

abbrev extend (ρ : A → W) (z : W) : A ⊕ Unit → W := Sum.elim ρ (fun _ => z)

theorem realize_allSets (ρ : A → W) (P : Body A) :
    (allSets P).Realize ρ ↔ ∀ z : W, (P Sum.inl (Sum.inr ())).Realize (extend ρ z) := by
  rw [allSets,Language.Formula.realize_iAlls]
  constructor
  · exact fun h z => h (fun _ => z)
  · intro h v
    have he : v = fun _ => v () := funext fun ⟨⟩ => rfl
    exact he ▸ h (v ())

theorem realize_allIn (hW : Transitive W) (ρ : A → W) (a : A) (P : Body A) :
    (allIn a P).Realize ρ ↔ ∀ (z : ZFSet.{u}) (hz : z ∈ (ρ a).1),
      (P Sum.inl (Sum.inr ())).Realize (extend ρ ⟨z,hW (ρ a).2 hz⟩) := by
  rw [allIn,realize_allSets]
  simp only [Language.Formula.realize_imp,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun h z hz => h ⟨z,hW (ρ a).2 hz⟩ hz,fun h z hz => h z hz⟩

theorem realize_exIn (hW : Transitive W) (ρ : A → W) (a : A) (P : Body A) :
    (exIn a P).Realize ρ ↔ ∃ (z : ZFSet.{u}) (hz : z ∈ (ρ a).1),
      (P Sum.inl (Sum.inr ())).Realize (extend ρ ⟨z,hW (ρ a).2 hz⟩) := by
  simp only [exIn,Language.Formula.realize_not,realize_allIn hW,not_forall,not_not,exists_prop]

def isSubset (a b : A) : Fml A := allIn a fun i z => isMem z (i b)

theorem realize_isSubset (hW : Transitive W) (ρ : A → W) (a b : A) :
    (isSubset a b).Realize ρ ↔ (ρ a).1 ⊆ (ρ b).1 := by
  simp only [isSubset,realize_allIn hW,realize_isMem,extend,Sum.elim_inl,Sum.elim_inr]; rfl

def isSingleton (s a : A) : Fml A :=
  isMem a s ⊓ allIn s fun i z => isEq z (i a)

def isUnorderedPair (p a b : A) : Fml A :=
  isMem a p ⊓ isMem b p ⊓ allIn p fun i z => isEq z (i a) ⊔ isEq z (i b)

def isPair (p a b : A) : Fml A :=
  exIn p fun i s => isSingleton s (i a) ⊓
    exIn (i p) fun j d => isUnorderedPair d (j (i a)) (j (i b)) ⊓ isUnorderedPair (j (i p)) (j s) d

theorem realize_isSingleton (hW : Transitive W) (ρ : A → W) (s a : A) :
    (isSingleton s a).Realize ρ ↔ (ρ s).1 = {(ρ a).1} := by
  simp only [isSingleton,Language.Formula.realize_inf,realize_isMem,realize_allIn hW,
    realize_isEq,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨ha,h⟩; apply ZFSet.ext; intro z
    rw [ZFSet.mem_singleton]; exact ⟨h z,fun he => he.symm ▸ ha⟩
  · intro he; rw [he]; simp

theorem realize_isUnorderedPair (hW : Transitive W) (ρ : A → W) (p a b : A) :
    (isUnorderedPair p a b).Realize ρ ↔ (ρ p).1 = ({(ρ a).1,(ρ b).1} : ZFSet) := by
  simp only [isUnorderedPair,Language.Formula.realize_inf,Language.Formula.realize_sup,realize_isMem,realize_allIn hW,
    realize_isEq,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨⟨ha,hb⟩,h⟩; apply ZFSet.ext; intro z
    rw [ZFSet.mem_pair]; exact ⟨h z,fun he => he.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩
  · intro he; rw [he]; simp

theorem realize_isPair (hW : Transitive W) (ρ : A → W) (p a b : A) :
    (isPair p a b).Realize ρ ↔ (ρ p).1 = ZFSet.pair (ρ a).1 (ρ b).1 := by
  simp only [isPair,realize_exIn hW,Language.Formula.realize_inf,realize_isSingleton hW,
    realize_isUnorderedPair hW,extend,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨_,_,rfl,_,_,rfl,h⟩; exact h
  · intro he; rw [he]
    exact ⟨_,ZFSet.mem_pair.2 (Or.inl rfl),rfl,_,ZFSet.mem_pair.2 (Or.inr rfl),rfl,rfl⟩

def memEval (z r x : A) : Fml A :=
  exIn r fun i p => exIn p fun j d => exIn d fun k b =>
    isPair (k (j p)) (k (j (i x))) b ⊓ isMem (k (j (i z))) b

theorem realize_memEval (hW : Transitive W) (ρ : A → W) (z r x : A) :
    (memEval z r x).Realize ρ ↔ (ρ z).1 ∈ app (ρ r).1 (ρ x).1 := by
  simp only [memEval,realize_exIn hW,Language.Formula.realize_inf,realize_isPair hW,
    realize_isMem,extend,Sum.elim_inl,Sum.elim_inr,mem_app]
  constructor
  · rintro ⟨p,hp,d,hd,b,hb,he,hz⟩
    exact ⟨b,he ▸ hp,hz⟩
  · rintro ⟨b,hpair,hb⟩
    exact ⟨_,hpair,_,ZFSet.mem_pair.2 (Or.inr rfl),b,ZFSet.mem_pair.2 (Or.inr rfl),rfl,hb⟩

private theorem trans_app (hW : Transitive W) {z r x : ZFSet.{u}} (hr : r ∈ W)
    (hz : z ∈ app r x) : z ∈ W := by
  obtain ⟨b,hb,hz⟩ := mem_app.1 hz
  have hp := hW hr hb
  have hd := hW hp (ZFSet.mem_pair.2 (Or.inr rfl) : ({x,b} : ZFSet) ∈ ZFSet.pair x b)
  exact hW (hW hd (ZFSet.mem_pair.2 (Or.inr rfl))) hz

theorem ext_on {a b : ZFSet.{u}} (ha : ∀ z ∈ a, z ∈ W)
    (hb : ∀ z ∈ b, z ∈ W) (h : ∀ z : W, z.1 ∈ a ↔ z.1 ∈ b) : a = b := by
  apply ZFSet.ext; intro z
  exact ⟨fun hz => (h ⟨z,ha z hz⟩).1 hz, fun hz => (h ⟨z,hb z hz⟩).2 hz⟩

def isValue (y r x : A) : Fml A :=
  allSets fun i z => (isMem z (i y)).iff (memEval z (i r) (i x))

theorem realize_isValue (hW : Transitive W) (ρ : A → W) (y r x : A) :
    (isValue y r x).Realize ρ ↔ (ρ y).1 = app (ρ r).1 (ρ x).1 := by
  simp only [isValue,realize_allSets,Language.Formula.realize_iff,realize_isMem,realize_memEval hW,
    extend,Sum.elim_inl,Sum.elim_inr]
  exact ⟨ext_on (fun _ h => hW (ρ y).2 h) (fun _ => trans_app hW (ρ r).2),fun h _ => h ▸ Iff.rfl⟩

def exSets {α : Type} (P : Body α) : Fml α := (allSets (fun i z => (P i z).not)).not

theorem realize_exSets {α : Type} (ρ : α → W) (P : Body α) :
    (exSets P).Realize ρ ↔ ∃ z : W, (P Sum.inl (Sum.inr ())).Realize (extend ρ z) := by
  simp only [exSets,Language.Formula.realize_not,realize_allSets,not_forall,not_not]


/-- Pairing and evaluation on functions are operations in a transitive elementary class. -/
structure Closed (W : Set ZFSet.{u}) : Prop where
  trans : Transitive W
  pair : ∀ ⦃x y : ZFSet⦄, x ∈ W → y ∈ W → ZFSet.pair x y ∈ W
  app : ∀ ⦃f x : ZFSet⦄, f ∈ W → x ∈ W → Material.app f x ∈ W

inductive Expr (A : Type) where
  | var (i : A)
  | pair (a b : Expr A)
  | app (f a : Expr A)

namespace Expr

def eval : Expr A → (A → ZFSet.{u}) → ZFSet.{u}
  | .var i, ρ => ρ i
  | .pair a b, ρ => ZFSet.pair (a.eval ρ) (b.eval ρ)
  | .app f a, ρ => Material.app (f.eval ρ) (a.eval ρ)

theorem closed (c : Closed W) (e : Expr A) (ρ : A → W) : e.eval (Subtype.val ∘ ρ) ∈ W := by
  induction e with
  | var i => exact (ρ i).prop
  | pair _ _ ih jh => exact c.pair ih jh
  | app _ _ ih jh => exact c.app ih jh

private def binaryFormula {B : Type} (f g : ∀ {D : Type}, (B → D) → D → Fml D)
    (op : ∀ {D : Type}, D → D → D → Fml D) (y : B) : Fml B :=
  exSets fun i a => exSets fun j b => f (j ∘ i) (j a) ⊓ g (j ∘ i) b ⊓ op (j (i y)) (j a) b

def formula : Expr A → ∀ {B : Type}, (A → B) → B → Fml B
  | .var k, _, ρ, y => isEq y (ρ k)
  | .pair a b, _, ρ, y => binaryFormula (fun i => a.formula (i ∘ ρ)) (fun i => b.formula (i ∘ ρ)) isPair y
  | .app f a, _, ρ, y => binaryFormula (fun i => f.formula (i ∘ ρ)) (fun i => a.formula (i ∘ ρ)) isValue y

theorem realize_formula (c : Closed W) (e : Expr A) {B : Type} (ρ : A → B) (y : B) (v : B → W) :
    (e.formula ρ y).Realize v ↔ (v y).val = e.eval (Subtype.val ∘ v ∘ ρ) := by
  induction e generalizing B with
  | var k => exact realize_isEq _ _ _
  | pair a b ha hb =>
    simp only [formula,binaryFormula,realize_exSets,Language.Formula.realize_inf,ha,hb,realize_isPair c.trans]
    change (∃ x w : W, (x.val = a.eval (Subtype.val ∘ v ∘ ρ) ∧ w.val = b.eval (Subtype.val ∘ v ∘ ρ)) ∧
      (v y).val = ZFSet.pair x.val w.val) ↔ _
    exact ⟨fun ⟨_,_,⟨hx,hw⟩,he⟩ => he.trans (congrArg₂ _ hx hw), fun he =>
      ⟨⟨_,a.closed c (v ∘ ρ)⟩,⟨_,b.closed c (v ∘ ρ)⟩,⟨rfl,rfl⟩,he⟩⟩
  | app f a hf ha =>
    simp only [formula,binaryFormula,realize_exSets,Language.Formula.realize_inf,hf,ha,realize_isValue c.trans]
    change (∃ x w : W, (x.val = f.eval (Subtype.val ∘ v ∘ ρ) ∧ w.val = a.eval (Subtype.val ∘ v ∘ ρ)) ∧
      (v y).val = Material.app x.val w.val) ↔ _
    exact ⟨fun ⟨_,_,⟨hx,hw⟩,he⟩ => he.trans (congrArg₂ _ hx hw), fun he =>
      ⟨⟨_,f.closed c (v ∘ ρ)⟩,⟨_,a.closed c (v ∘ ρ)⟩,⟨rfl,rfl⟩,he⟩⟩

end Expr
end
end Cotorsion.InverseSystem.Material
