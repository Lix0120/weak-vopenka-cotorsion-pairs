import WvpCpc.Precover.AffineClasses
import Mathlib.CategoryTheory.CofilteredSystem

namespace Cotorsion
open Function Set CategoryTheory Opposite
universe u v
noncomputable section

theorem InverseSets.nonempty_of_finite {D : Type u} [SemilatticeSup D] (U : InverseSets.{u,v} D)
    (finite : ∀ i, Finite (U.obj i)) (inh : ∀ i, Nonempty (U.obj i)) : Nonempty U.Sections := by
  let F : Dᵒᵖ ⥤ Type v := {
    obj := fun i => U.obj i.unop
    map := fun f => U.res (leOfHom f.unop)
    map_id := fun _ => funext (U.res_self _)
    map_comp := fun f g => funext fun x => (U.res_comp (leOfHom g.unop) (leOfHom f.unop) x).symm }
  letI : ∀ i, Finite (F.obj i) := fun i => finite i.unop
  letI : ∀ i, Nonempty (F.obj i) := fun i => inh i.unop
  obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system F
  exact ⟨fun i => s (op i),fun _ _ h => hs (homOfLE h).op⟩

namespace PointedBasis.Translations
variable {D : Type u} [SemilatticeSup D] {P : PointedBasis.{u,v} D} (T : P.Translations)

def refineSection {a i : D} (h : a ≤ i) {b : P.B a} {c : P.B i} (hc : P.point h c = some b)
    (s : (T.fiber a b).Sections) : (T.fiber i c).Sections := by
  refine ⟨fun j => ⟨P.mask j.prop c (s.val ⟨j.val,h.trans j.prop⟩).val,P.mask_idem _ _ _⟩,?_⟩
  intro j k g
  apply Subtype.ext
  have e := congrArg Subtype.val (s.prop ⟨j.val,h.trans j.prop⟩ ⟨k.val,h.trans k.prop⟩ g)
  change P.push g _ + P.mask (h.trans j.prop) b (T.shift g) = _ at e
  change P.push g (P.mask k.prop c _) + P.mask j.prop c (T.shift g) = P.mask j.prop c _
  rw [← e,map_add,P.mask_push j.prop g,P.mask_nested h j.prop hc]

theorem res_allowed {a i : D} (h : a ≤ i) {x : P.Vec i} (hx : T.Allowed i x) :
    T.Allowed a (T.system.res h x) := by
  classical
  intro b s
  let j : Ici a := ⟨i,h⟩
  let o : Ici a := ⟨a,le_rfl⟩
  have Eq : P.mask h b x = (s.val j).val := by
    ext c
    by_cases hc : P.point h c = some b
    · have hv := hx c (T.refineSection h hc s)
      change x c = P.mask (le_refl i) c (s.val j).val c at hv
      simpa [P.mask_apply,hc,P.point_self] using hv
    · have hm := congrArg (fun v : P.Vec i => v c) (s.val j).prop
      change P.mask h b (s.val j).val c = _ at hm
      simpa [P.mask_apply,hc] using hm
  have eqn := congrArg Subtype.val (s.prop o j h)
  change P.push h (s.val j).val + P.mask (le_refl a) b (T.shift h) = (s.val o).val at eqn
  have eqn' : P.mask (le_refl a) b (T.system.res h x) = (s.val o).val := by
    change P.mask (le_refl a) b (P.push h x + T.shift h) = _
    rw [map_add,P.mask_push (le_refl a) h,Eq,eqn]
  simpa [P.mask_apply,P.point_self,o] using congrArg (fun v : P.Vec a => v b) eqn'

/-- The affine inverse limit in the claim of Theorem 2.1. -/
theorem section_of_affine (hc : BoundedSubadditive D)
    (zero : ∀ s : P.linearSystem.Sections, ∀ i, s.val i = (0 : P.Vec i)) :
    Nonempty T.system.Sections := by
  let U : InverseSets D := {
    obj := fun i => {x : P.Vec i // T.Allowed i x}
    res := fun h x => ⟨T.system.res h x.val,T.res_allowed h x.prop⟩
    res_self := fun i x => Subtype.ext (T.system.res_self i x.val)
    res_comp := fun h g x => Subtype.ext (T.system.res_comp h g x.val) }
  obtain ⟨s⟩ := U.nonempty_of_finite (T.finite_allowed hc) (T.nonempty_allowed hc zero)
  exact ⟨fun i => (s.val i).val,fun i j h => congrArg Subtype.val (s.prop i j h)⟩

end PointedBasis.Translations
end
end Cotorsion
