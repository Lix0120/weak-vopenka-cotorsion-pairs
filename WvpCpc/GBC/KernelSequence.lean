import WvpCpc.GBC.Submodules

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
variable {R : RingFields M} {X Y : Fields M} {f : M}
noncomputable section

private theorem kernelCarrier_exists (V z f : M) : ∃ K, ∀ x, r x K ↔ r x V ∧ h.value f x = z := by
  let p : Elementary 0 3 := Elementary.valueOf 1 0 2
  obtain ⟨K,hK⟩ := h.separate p Fin.elim0 (fun i => Fin.elim0 i) ![f,z] V
  refine ⟨K,fun x => (hK x).trans (and_congr_right (fun _ => ?_))⟩
  change (Elementary.valueOf 1 0 2).realize r Fin.elim0 (Fin.cons x ![f,z]) ↔ _
  rw [Elementary.realize_valueOf,h.valueOf_iff]
  exact eq_comm

def kernelCarrier (V z f : M) := (kernelCarrier_exists h V z f).choose
theorem mem_kernelCarrier {V z g x : M} : r x (kernelCarrier h V z g) ↔ r x V ∧ h.value g x = z := (kernelCarrier_exists h V z g).choose_spec x

def kernel (R : RingFields M) (X Y : Fields M) (f : M) := submodule h R X (kernelCarrier h (X 0) (Y 1) f)

theorem kernel_closed (src : RightModule h R X) (tgt : RightModule h R Y) (lin : Linear h (R 0) X Y f) :
    Closed (h:=h) (kernelCarrier h (X 0) (Y 1) f) R X := by
  refine ⟨fun _ hx => ((mem_kernelCarrier h).1 hx).1,(mem_kernelCarrier h).2 ⟨src.zero_mem,lin.map_zero h src tgt⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hx,ex⟩ := (mem_kernelCarrier h).1 hx
    obtain ⟨hy,ey⟩ := (mem_kernelCarrier h).1 hy
    exact (mem_kernelCarrier h).2 ⟨h.bin_mem src.add_func hx hy,by rw [lin.map_add _ hx _ hy,ex,ey,tgt.zero_add _ tgt.zero_mem]⟩
  · intro a ha x hx
    obtain ⟨hx,ex⟩ := (mem_kernelCarrier h).1 hx
    exact (mem_kernelCarrier h).2 ⟨h.bin_mem src.smul_func ha hx,by rw [lin.map_smul _ ha _ hx,ex,tgt.smul_zero _ ha]⟩

theorem kernel_exact (src : RightModule h R X) (tgt : RightModule h R Y) (lin : Linear h (R 0) X Y f)
    (onto : ∀ y, r y (Y 0) → ∃ x, r x (X 0) ∧ h.value f x = y) :
    ExactSequence h (R 0) (kernel h R X Y f) X Y (h.identity (kernel h R X Y f 0)) f := by
  have cl := kernel_closed h src tgt lin
  refine ⟨cl.inclusion,lin,fun x hx y hy e => (h.identity_value hx).symm.trans (e.trans (h.identity_value hy)),onto,fun x hx => ?_⟩
  constructor
  · intro ex
    have e := (mem_kernelCarrier h).2 ⟨hx,ex⟩
    exact ⟨x,e,h.identity_value e⟩
  · rintro ⟨y,hy,ey⟩
    exact ((h.identity_value hy).symm.trans ey) ▸ ((mem_kernelCarrier h).1 hy).2

theorem kernel_module (ring : RingAxioms h R) (src : RightModule h R X) (tgt : RightModule h R Y) (lin : Linear h (R 0) X Y f) :
    RightModule h R (kernel h R X Y f) := (kernel_closed h src tgt lin).module ring src

end
end Cotorsion.GBC.InternalModule
