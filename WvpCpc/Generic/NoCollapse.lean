import WvpCpc.Generic.RelStages
import WvpCpc.Generic.CollapseThread

namespace Cotorsion.Generic.Tower
open CategoryTheory Cardinal Set Function OneRing
universe u
noncomputable section
variable {S : Type u} {arity : S → ℕ} {κ : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] (T : Tower arity κ)

private abbrev Tag (i : Ordinal.{u}) := Option (Prior i)

private def target (i : Ordinal.{u}) : Tag i → Ordinal.{u}
  | none => i
  | some l => (prior l).val

private abbrev At (i : Ordinal.{u}) (X : RelStructure.{u} arity) (t : Tag i) :=
  {f : X ⟶ T.obj (target i t) // t ≠ none → Injective f.toFun}

private def tagged (i : Ordinal.{u}) (X : RelStructure.{u} arity) : T.F i X ≃ Σ t, T.At i X t where
  toFun
    | .inl f => ⟨none,f,fun h => (h rfl).elim⟩
    | .inr ⟨l,f⟩ => ⟨some l,f.val,fun _ => f.prop⟩
  invFun
    | ⟨none,f⟩ => .inl f.val
    | ⟨some l,f⟩ => .inr ⟨l,f.val,f.prop (by simp)⟩
  left_inv x := by rcases x with (f|⟨l,f⟩) <;> rfl
  right_inv x := by rcases x with ⟨_|l,f⟩ <;> rfl

private def taggedRes {i : Ordinal.{u}} {X Y : RelStructure.{u} arity} (a : Generic.Inj X Y) {t : Tag i}
    (f : T.At i Y t) : T.At i X t := ⟨a.val ≫ f.val,fun ht => (f.prop ht).comp a.prop⟩

omit [Fact (ℵ₀ ≤ κ)] in
private theorem tagged_restrict {i : Ordinal.{u}} {X Y : RelStructure.{u} arity} (a : Generic.Inj X Y) (f : T.F i Y) :
    T.tagged i X (T.restrictF a f) = ⟨(T.tagged i Y f).1,T.taggedRes a (T.tagged i Y f).2⟩ := by
  rcases f with (f|⟨l,f⟩) <;> rfl

def request (j : Ordinal.{u}) (v : (T.obj j).Carrier) : SmallSets κ (T.obj j).Carrier :=
  ⟨{v},by simpa using (one_le_aleph0.trans (Fact.out (p := ℵ₀ ≤ κ)))⟩

/-- The union of the local arrows along the generic collapse play is a name for a
homomorphism. Generic uniqueness excludes a thread through the nonbase summands. -/
theorem noCollapse (i j : Ordinal.{u}) :
    IsEmpty (((T.stageSets i j).pointedBasis (T.stageBase i j)).CollapseThread (T.request j)) := by
  classical
  constructor
  intro z
  let X := T.obj j
  let G (l : List X.Carrier) := T.structures.obj (Stage.rep T j (z.stage l))
  let p (l : List X.Carrier) := T.tagged i (G l) (z.label l).val
  let t := (p []).1
  have nat (v : X.Carrier) (l : List X.Carrier) :
      p l = ⟨(p (v::l)).1,T.taggedRes (T.arrow (Stage.transition T j (z.grows v l))) (p (v::l)).2⟩ := by
    have e := ((T.stageSets i j).point_eq_some (T.stageBase i j) _ _ _).mp (z.coherent v l)
    apply (congrArg (T.tagged i (G l)) e.symm).trans
    exact T.tagged_restrict _ _
  have tag (l : List X.Carrier) : (p l).1 = t := by
    induction l with | nil => rfl | cons v l ih => exact (congrArg Sigma.fst (nat v l)).symm.trans ih
  let f (l : List X.Carrier) : T.At i (G l) t := tag l ▸ (p l).2
  have Eq (l : List X.Carrier) : p l = ⟨t,f l⟩ :=
    Sigma.ext (tag l) (eqRec_heq (tag l) (p l).2).symm
  have coh (v : X.Carrier) (l : List X.Carrier) :
      (T.arrow (Stage.transition T j (z.grows v l))).val ≫ (f (v::l)).val = (f l).val := by
    have e := nat v l
    rw [Eq l,Eq (v::l)] at e
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp e.symm).2)
  let F : PartialMaps X (T.obj (target i t)) := {
    dom := fun l => (z.stage l).val
    grow := z.grows
    covers := fun v l => z.covers v l (mem_singleton v)
    localHom := fun l => (Stage.iso T j (z.stage l)).inv ≫ (f l).val
    coherent := fun v l => RelStructure.Hom.ext (fun x => by
      have e := congrArg (fun g : G l ⟶ T.obj (target i t) => g.toFun (Stage.atVertex T j (z.stage l) x.prop)) (coh v l)
      change (f (v::l)).val.toFun ((T.arrow (Stage.transition T j (z.grows v l))).val.toFun _) = _ at e
      rw [Stage.transition_atVertex] at e
      exact e) }
  let h := T.le_of_name F.name
  let g := T.hom h
  have all (l : List X.Carrier) : (f l).val = (Stage.embed T j (z.stage l)).val ≫ g := by
    apply RelStructure.Hom.ext
    intro v
    let x := (Stage.embed T j (z.stage l)).val.toFun v
    have hx : x ∈ F.dom l := by
      change x ∈ (z.stage l).val
      rw [← Stage.range_embed T j (z.stage l)]
      exact Set.mem_range_self v
    have hv : Stage.atVertex T j (z.stage l) hx = v :=
      (Stage.embed T j (z.stage l)).prop (Stage.embed_atVertex T j _ hx)
    have eqn := T.agree h F.name (F.decides l hx)
    change (f l).val.toFun (Stage.atVertex T j (z.stage l) hx) = g.toFun x at eqn
    rw [hv] at eqn
    exact eqn
  let global : T.At i X t := ⟨g,fun ht => F.injective_ground g (fun _ _ _ e => T.agree h F.name e)
    (fun l => ((f l).prop ht).comp (iso_injective (Stage.iso T j (z.stage l)).symm))⟩
  let b := (T.tagged i X).symm ⟨t,global⟩
  have eb : b = (T.unique_F i j).some.default := (T.unique_F i j).some.uniq b
  apply (z.label []).prop
  change (z.label []).val = T.restrictF (Stage.embed T j (z.stage [])) (T.unique_F i j).some.default
  rw [← eb]
  apply (T.tagged i (G [])).injective
  change p [] = T.tagged i (G []) (T.restrictF _ b)
  rw [T.tagged_restrict,Eq [],show T.tagged i X b = ⟨t,global⟩ from (T.tagged i X).apply_symm_apply _]
  exact congrArg (Sigma.mk t) (Subtype.ext (all []))

theorem noPoint (i j : Ordinal.{u}) (a : SmallSets κ (T.obj j).Carrier) :
    let P := (T.stageSets i j).pointedBasis (T.stageBase i j)
    ¬ ∃ f : ∀ s : Ici a, P.B s.val, ∀ s t (h : s ≤ t), P.point (show s.val ≤ t.val from h) (f t) = some (f s) := by
  dsimp only
  rintro ⟨f,hf⟩
  let d : List (T.obj j).Carrier → SmallSets κ (T.obj j).Carrier := List.foldr (fun v s => T.request j v ⊔ s) a
  have ha (l) : a ≤ d l := by induction l with | nil => rfl | cons v l ih => exact le_trans ih le_sup_right
  exact (T.noCollapse i j).false ⟨d,fun _ _ => le_sup_right,fun _ _ => le_sup_left,
    fun l => f (⟨d l,ha l⟩ : Ici a),fun v l => hf (⟨d l,ha l⟩ : Ici a) (⟨d (v::l),ha (v::l)⟩ : Ici a) (show d l ≤ d (v::l) from le_sup_right)⟩

end
end Cotorsion.Generic.Tower
