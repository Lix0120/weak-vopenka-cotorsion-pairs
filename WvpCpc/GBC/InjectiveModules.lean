import WvpCpc.GBC.ExtensionPoints

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {I E A : Fields M} {j p t : M}

/-- A retraction of the kernel inclusion gives an internal linear section of the quotient. -/
theorem ExactSequence.section_of_retraction (seq : ExactSequence h (R 0) I E A j p)
    (hI : RightModule h R I) (hE : RightModule h R E) (hA : RightModule h R A)
    (lin : Linear h (R 0) E I t) (ret : ∀ x, r x (I 0) → h.value t (h.value j x) = x) :
    ∃ s, Linear h (R 0) A E s ∧ ∀ x, r x (A 0) → h.value p (h.value s x) = x := by
  let K := kernelCarrier h (E 0) (I 1) t
  have k (x : M) : r x K ↔ r x (E 0) ∧ h.value t x = I 1 := mem_kernelCarrier ..
  have onto (x : M) (hx : r x (A 0)) : ∃ y, r y K ∧ h.value p y = x := by
    obtain ⟨a,ha,pa⟩ := seq.surjective x hx
    have ta := h.value_mem lin.func ha
    have ja := h.value_mem seq.left.func ta
    obtain ⟨y,hy,ey⟩ := hE.difference ha ja
    have te := lin.map_add y hy _ ja
    have pe := seq.right.map_add y hy _ ja
    rw [← ey,ret _ ta] at te
    rw [← ey,(seq.exact _ ja).2 ⟨_,ta,rfl⟩,hA.add_zero (h.value_mem seq.right.func hy)] at pe
    exact ⟨y,(k y).2 ⟨hy,hI.add_right_cancel (h.value_mem lin.func hy) hI.zero_mem ta (te.symm.trans (hI.zero_add _ ta).symm)⟩,pe.symm.trans pa⟩
  have inj {x y : M} (hx : r x K) (hy : r y K) (eqn : h.value p x = h.value p y) : x = y := by
    obtain ⟨a,⟨ha,ea⟩,_⟩ := seq.difference hE hA ((k x).1 hx).1 ((k y).1 hy).1 eqn
    have te := lin.map_add _ (h.value_mem seq.left.func ha) y ((k y).1 hy).1
    rw [← ea,ret _ ha,((k x).1 hx).2,((k y).1 hy).2,hI.add_zero ha] at te
    rw [← te,seq.left.map_zero h hI hE,hE.zero_add _ ((k y).1 hy).1] at ea
    exact ea
  obtain ⟨Z,s,fs,es⟩ := h.equation_table (h.classMap_const K)
    ((h.classMap_const p).apply h h.classMap_second) h.classMap_first (A 0)
    (fun x hx => by simpa using onto x hx)
  have val (x : M) (hx : r x (A 0)) : r (h.value s x) K ∧ h.value p (h.value s x) = x := by
    simpa using es x hx
  have tgt := h.IsFunction_of_values fs (fun x hx => ((k _).1 (val x hx).1).1)
  have cl := kernel_closed h hE hI lin
  refine ⟨s,⟨tgt,?_,?_⟩,fun x hx => (val x hx).2⟩
  · intro x hx y hy
    apply inj (val _ (h.bin_mem hA.add_func hx hy)).1 (cl.add_mem _ (val x hx).1 _ (val y hy).1)
    rw [(val _ (h.bin_mem hA.add_func hx hy)).2,seq.right.map_add _ (h.value_mem tgt hx) _ (h.value_mem tgt hy),(val x hx).2,(val y hy).2]
  · intro a ha x hx
    apply inj (val _ (h.bin_mem hA.smul_func ha hx)).1 (cl.smul_mem _ ha _ (val x hx).1)
    rw [(val _ (h.bin_mem hA.smul_func ha hx)).2,seq.right.map_smul _ ha _ (h.value_mem tgt hx),(val x hx).2]

/-- A module admitting retractions from every extension is right orthogonal to every module. -/
theorem orthogonal_of_injective (hI : RightModule h R I)
    (split : ∀ (E : Fields M), RightModule h R E → ∀ j, Linear h (R 0) I E j →
      (∀ x, r x (I 0) → ∀ y, r y (I 0) → h.value j x = h.value j y → x = y) →
      ∃ t, Linear h (R 0) E I t ∧ ∀ x, r x (I 0) → h.value t (h.value j x) = x)
    (C : Fin 2 → Set M) (hA : RightModule h R A) : Orthogonal h C R A I := by
  intro E e j p exactSeq
  have hE := (isModule_iff_rightModule h C R E).1 e
  have seq := (shortExact_iff h C).1 exactSeq
  obtain ⟨t,ht,rt⟩ := split E hE j seq.left seq.injective
  exact (hasSection_iff h C).2 (seq.section_of_retraction hI hE hA ht rt)

end Cotorsion.GBC.InternalModule
