import WvpCpc.GBC.CoherentEndExact

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G J X Y : Fields M}

/-- Stabilization of the augmentation sequence by the direct sum G. -/
theorem stabilized_sequence (N : NaturalNumbers h) (ring : RingAxioms h R) (mJ : RightModule h R J)
    (mX : RightModule h R X) (P : Product (h:=h) R (rightRegular h R) J)
    {j p a b : M} (E : ExactSequence h (R 0) J X Y j p)
    (incl : Linear h (R 0) X (rightRegular h R) a) (proj : Linear h (R 0) (rightRegular h R) X b)
    (split : h.compose a b=h.identity (X 0))
    {I f : M} (inf : Injection h N.set I f) :
    let G := DirectSum.fields N I R P.obj
    ∃ l q, ExactSequence h (R 0) G G Y l q := by
  let G := DirectSum.fields N I R P.obj
  let A := rightRegular_module h ring
  have mG := DirectSum.module N P.module ring (I:=I)
  obtain ⟨K⟩ := product_exists ring mJ mG
  obtain ⟨V⟩ := product_exists ring mX mG
  have Jsplit : h.compose (P.inr A mJ) P.snd=h.identity (J 0) := h.function_ext
    (h.compose_function (P.inr_linear A mJ).func P.snd_linear.func) (h.identity_function _) (fun x mx =>
      (h.compose_value (P.inr_linear A mJ).func mx).trans (((P.inr_values A mJ mx).2).trans (h.identity_value mx).symm))
  obtain ⟨c,d,C,D,cd,dc⟩ := absorb N ring mJ P.module inf (P.inr_linear A mJ) P.snd_linear Jsplit K
  have inc := Linear.compose h mX incl (P.inl_linear A mJ)
  have pr := Linear.compose h P.module P.fst_linear proj
  have Xsplit : h.compose (h.compose a (P.inl A mJ)) (h.compose P.fst b)=h.identity (X 0) := by
    apply h.function_ext (h.compose_function inc.func pr.func) (h.identity_function _)
    intro x mx
    rw [h.compose_value inc.func mx,h.compose_value P.fst_linear.func (h.value_mem inc.func mx),h.compose_value incl.func mx,(P.inl_values A mJ (h.value_mem incl.func mx)).1,
      ← h.compose_value incl.func mx,split]
  obtain ⟨e,g,F,H,eg,ge⟩ := absorb N ring mX P.module inf inc pr Xsplit V
  obtain ⟨l,q,VX⟩ := product_exact mJ mX mG K V E
  exact ⟨_,_,exact_iso mG mG VX C D F H dc cd ge eg⟩

end
end Cotorsion.GBC.InternalModule.CoherentEnd
