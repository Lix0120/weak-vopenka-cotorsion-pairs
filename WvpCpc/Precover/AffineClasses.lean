import WvpCpc.Precover.AffineBasis
import Mathlib.Order.LatticeIntervals

namespace Cotorsion.PointedBasis.Translations
open Function Set
universe u v
noncomputable section

variable {D : Type u} [SemilatticeSup D] {P : PointedBasis.{u,v} D} (T : P.Translations)

def fiber (a : D) (b : P.B a) : InverseSets (Ici a) where
  obj i := {x : P.Vec i.val // P.mask i.prop b x = x}
  res {i j} h x := ⟨P.push (show i.val ≤ j.val from h) x.val + P.mask i.prop b (T.shift h), by
    rw [map_add,P.mask_push i.prop h,P.mask_idem,x.prop]⟩
  res_self i x := Subtype.ext (by dsimp; rw [P.push_self,T.shift_self,map_zero,add_zero])
  res_comp h g x := Subtype.ext (by
    dsimp
    rw [map_add,P.push_comp h g,T.shift_comp h g,map_add,P.mask_push _ h,add_assoc])

def fiberZero (a : D) (b : P.B a) (i : Ici a) : (T.fiber a b).obj i := ⟨0,map_zero _⟩

theorem fiber_subsingleton (zero : ∀ s : P.linearSystem.Sections, ∀ i, s.val i = (0 : P.Vec i)) (a : D) (b : P.B a) :
    Subsingleton (T.fiber a b).Sections := by
  constructor
  intro s t
  let z (i : D) (hi : i ∈ Ici a) : P.Vec i := (s.val ⟨i,hi⟩).val - (t.val ⟨i,hi⟩).val
  have hz (i : D) (hi : i ∈ Ici a) (j : D) (hj : j ∈ Ici a) (h : i ≤ j) :
      P.linearSystem.res h (z j hj) = z i hi := by
    have hs := congrArg Subtype.val (s.prop ⟨i,hi⟩ ⟨j,hj⟩ h)
    have ht := congrArg Subtype.val (t.prop ⟨i,hi⟩ ⟨j,hj⟩ h)
    change P.push h _ + P.mask hi b (T.shift h) = _ at hs ht
    change P.push h (_ - _) = _ - _
    rw [map_sub,← hs,← ht,add_sub_add_right_eq_sub]
  have cof : IsCofinal (Ici a) := fun i => ⟨i ⊔ a,le_sup_right,le_sup_left⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact (P.linearSystem.extend_eq cof z hz i.val i.prop).symm.trans (zero _ _)

theorem finite_bad (hc : BoundedSubadditive D) (a : D) :
    {b | ¬ ∃ s : (T.fiber a b).Sections, s.val ⟨a,le_refl a⟩ = T.fiberZero a b _}.Finite := by
  apply InverseSets.finite_exceptions (hc.ici a)
  intro i j h
  apply (P.finite_masks i.prop (T.shift h)).subset
  intro b hb
  by_contra hm
  apply hb
  apply Subtype.ext
  change P.push h 0 + P.mask i.prop b (T.shift h) = 0
  rw [map_zero,zero_add]
  exact not_ne_iff.mp hm

def Allowed (a : D) (x : P.Vec a) : Prop :=
  ∀ b (s : (T.fiber a b).Sections), x b = (s.val ⟨a,le_refl a⟩).val b

theorem nonempty_allowed (hc : BoundedSubadditive D)
    (zero : ∀ s : P.linearSystem.Sections, ∀ i, s.val i = (0 : P.Vec i)) (a : D) :
    Nonempty {x : P.Vec a // T.Allowed a x} := by
  classical
  let q (b : P.B a) : ZMod 2 := if h : Nonempty (T.fiber a b).Sections then
    (h.some.val ⟨a,le_refl a⟩).val b else 0
  have eqn (b : P.B a) (s : (T.fiber a b).Sections) : q b = (s.val ⟨a,le_refl a⟩).val b := by
    have ex : Nonempty (T.fiber a b).Sections := ⟨s⟩
    simp only [q,dif_pos ex]
    rw [(T.fiber_subsingleton zero a b).elim ex.some s]
  let S := T.finite_bad hc a
  have hs (b : P.B a) (hb : q b ≠ 0) : b ∈ S.toFinset := by
    apply S.mem_toFinset.mpr
    rintro ⟨s,hs⟩
    apply hb
    rw [eqn b s,hs]
    rfl
  exact ⟨Finsupp.onFinset S.toFinset q hs,eqn⟩

theorem finite_allowed (hc : BoundedSubadditive D) (a : D) :
    Finite {x : P.Vec a // T.Allowed a x} := by
  classical
  let S := T.finite_bad hc a
  let f (x : {x : P.Vec a // T.Allowed a x}) (b : S.toFinset) : ZMod 2 := x.val b.val
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  ext b
  by_cases hb : b ∈ S.toFinset
  · exact congrFun h ⟨b,hb⟩
  · obtain ⟨s,_⟩ := not_not.mp (fun hh => hb (S.mem_toFinset.mpr hh))
    exact (x.prop b s).trans (y.prop b s).symm

end
end Cotorsion.PointedBasis.Translations
