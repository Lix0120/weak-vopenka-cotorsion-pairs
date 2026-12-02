import WvpCpc.GBC.SurjectiveMaps

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M}
noncomputable section

def pushoutKernel (h : Model r classes) (B C : Fields M) (j t : M) := h.image j (kernelCarrier h (B 0) (C 1) t)

structure ExtensionAlong (R : RingFields M) (B E A : Fields M) (j p : M) (C : Fields M) (t : M) where
  obj : Fields M
  quotient : M
  inclusion : M
  projection : M
  quotient_spec : QuotientModule (h:=h) R E (pushoutKernel h B C j t) obj quotient
  exact : ExactSequence h (R 0) C obj A inclusion projection
  left_comm : ∀ b, r b (B 0) → h.value quotient (h.value j b) = h.value inclusion (h.value t b)
  right_comm : ∀ e, r e (E 0) → h.value projection (h.value quotient e) = h.value p e

/-- Pushout of a short exact sequence along a surjective map out of its kernel. -/
theorem extensionAlong_exists (ring : RingAxioms h R) {B E A C : Fields M} (hB : RightModule h R B) (hE : RightModule h R E)
    (hA : RightModule h R A) (hC : RightModule h R C) {j p t : M} (seq : ExactSequence h (R 0) B E A j p) (lin : Linear h (R 0) B C t)
    (onto : ∀ c, r c (C 0) → ∃ b, r b (B 0) ∧ h.value t b = c) : Nonempty (ExtensionAlong (h:=h) R B E A j p C t) := by
  let K := kernelCarrier h (B 0) (C 1) t
  let S := pushoutKernel h B C j t
  have kcl := kernel_closed h hB hC lin
  have cl : Closed (h:=h) S R E := kcl.image hB hE seq.left
  obtain ⟨Y,q,Q⟩ := cl.quotient_exists ring hE
  have ker (x : M) (hx : r x S) : h.value p x = A 1 := by
    obtain ⟨b,hb,eq⟩ := h.mem_image.1 hx
    have hm := ((mem_kernelCarrier h).1 hb).1
    exact (seq.exact _ (eq ▸ h.value_mem seq.left.func hm)).2 ⟨b,hm,eq⟩
  obtain ⟨d,⟨hd,ed⟩,_⟩ := Q.desc hE cl hA seq.right ker
  have jq := seq.left.compose h hB Q.linear
  have kill (x : M) (hx : r x K) : h.value (h.compose j q) x = Y 1 := by
    have hm := ((mem_kernelCarrier h).1 hx).1
    rw [h.compose_value seq.left.func hm]
    exact (Q.kernel hE cl (h.value_mem seq.left.func hm)).2 (h.mem_image.2 ⟨x,hx,rfl⟩)
  obtain ⟨i,⟨hi,ei⟩,_⟩ := (lin.quotientByKernel hB hC onto).desc hB kcl Q.module jq kill
  have left (x : M) (hx : r x (B 0)) : h.value q (h.value j x) = h.value i (h.value t x) := (h.compose_value seq.left.func hx).symm.trans (ei x hx).symm
  have inj (c : M) (hc : r c (C 0)) (v : M) (hv : r v (C 0)) (eq : h.value i c = h.value i v) : c = v := by
    obtain ⟨x,hx,rfl⟩ := onto _ hc
    obtain ⟨y,hy,rfl⟩ := onto _ hv
    have ee := (left x hx).trans (eq.trans (left y hy).symm)
    obtain ⟨w,hw,ew⟩ := (Q.fibers _ (h.value_mem seq.left.func hx) _ (h.value_mem seq.left.func hy)).1 ee
    obtain ⟨z,hz,ez⟩ := h.mem_image.1 hw
    obtain ⟨hz,zt⟩ := (mem_kernelCarrier h).1 hz
    rw [← ez,← seq.left.map_add z hz y hy] at ew
    have e := seq.injective _ hx _ (h.bin_mem hB.add_func hz hy) ew
    rw [e,lin.map_add z hz y hy,zt,hC.zero_add _ (h.value_mem lin.func hy)]
  have surj (a : M) (ha : r a (A 0)) : ∃ y, r y (Y 0) ∧ h.value d y = a := by
    obtain ⟨x,hx,ex⟩ := seq.surjective _ ha
    exact ⟨h.value q x,h.value_mem Q.linear.func hx,(ed x hx).trans ex⟩
  have exactness (y : M) (hy : r y (Y 0)) : h.value d y = A 1 ↔ ∃ c, r c (C 0) ∧ h.value i c = y := by
    constructor
    · obtain ⟨x,hx,rfl⟩ := Q.onto _ hy
      intro e
      obtain ⟨b,hb,eb⟩ := (seq.exact _ hx).1 ((ed _ hx).symm.trans e)
      exact ⟨h.value t b,h.value_mem lin.func hb,(left _ hb).symm.trans (congrArg _ eb)⟩
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨b,hb,rfl⟩ := onto c hc
      rw [← left _ hb,ed _ (h.value_mem seq.left.func hb)]
      exact (seq.exact _ (h.value_mem seq.left.func hb)).2 ⟨b,hb,rfl⟩
  exact ⟨⟨Y,q,i,d,Q,⟨hi,hd,inj,surj,exactness⟩,left,ed⟩⟩

end
end Cotorsion.GBC.InternalModule
