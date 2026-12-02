import WvpCpc.GBC.QuotientModules

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace Model
variable (h)
def image (f S : M) := h.range (h.restrict f S)

theorem mem_image {f S y : M} : r y (h.image f S) ↔ ∃ x, r x S ∧ h.value f x = y := by
  rw [image,h.mem_range]
  constructor
  · rintro ⟨x,he⟩
    have hp := h.graphEntry_iff.1 he
    obtain ⟨t,ht,e⟩ := (h.mem_table _ _ _ _).1 hp
    obtain ⟨rfl,hy⟩ := h.opair_inj e
    change y = h.value (h.first (h.opair f x)) (h.second (h.opair f x)) at hy
    exact ⟨x,ht,by simpa using hy.symm⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x,h.graphEntry_iff.2 ?_⟩
    change r (h.opair x (h.value f x)) (h.table _ _ _ _)
    apply (h.mem_table _ _ _ _).2
    refine ⟨x,hx,?_⟩
    change h.opair x (h.value f x) = h.opair x (h.value (h.first (h.opair f x)) (h.second (h.opair f x)))
    simp

theorem classMap_image {f S : M → M} (hf : h.ClassMap f) (hS : h.ClassMap S) : h.ClassMap (fun x => h.image (f x) (S x)) :=
  (h.classMap_restrict hf hS).comp h h.classMap_range
end Model

namespace InternalModule
variable {R : RingFields M} {X Y : Fields M} {S f : M}

theorem Closed.image (cl : Closed (h:=h) S R X) (src : RightModule h R X) (tgt : RightModule h R Y) (lin : Linear h (R 0) X Y f) :
    Closed (h:=h) (h.image f S) R Y := by
  refine ⟨fun y hy => ?_,h.mem_image.2 ⟨_,cl.zero_mem,lin.map_zero h src tgt⟩,?_,?_⟩
  · obtain ⟨x,hx,rfl⟩ := h.mem_image.1 hy
    exact h.value_mem lin.func (cl.subset _ hx)
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := h.mem_image.1 hx
    obtain ⟨b,hb,rfl⟩ := h.mem_image.1 hy
    exact h.mem_image.2 ⟨_,cl.add_mem _ ha _ hb,lin.map_add _ (cl.subset _ ha) _ (cl.subset _ hb)⟩
  · intro s hs y hy
    obtain ⟨a,ha,rfl⟩ := h.mem_image.1 hy
    exact h.mem_image.2 ⟨_,cl.smul_mem _ hs _ ha,lin.map_smul _ hs _ (cl.subset _ ha)⟩

theorem Additive.add_zero {U z o : M} (A : Additive h U z o) {x : M} (hx : r x U) : h.bin o x z = x :=
  (A.comm x hx z A.zero_mem).trans (A.zero_add _ hx)

theorem Additive.add_right_cancel {U z o : M} (A : Additive h U z o) {x y a : M} (hx : r x U) (hy : r y U) (ha : r a U)
    (e : h.bin o x a = h.bin o y a) : x = y := by
  obtain ⟨n,hn,en⟩ := A.inverse a ha
  have eq := congrArg (fun t => h.bin o t n) e
  dsimp only at eq
  rwa [A.assoc _ hx _ ha _ hn,A.assoc _ hy _ ha _ hn,A.comm _ ha _ hn,en,A.add_zero hx,A.add_zero hy] at eq

theorem Additive.difference {U z o : M} (A : Additive h U z o) {x y : M} (hx : r x U) (hy : r y U) :
    ∃ s, r s U ∧ x = h.bin o s y := by
  obtain ⟨n,hn,en⟩ := A.inverse y hy
  exact ⟨_,h.bin_mem A.add_func hx hn,by rw [A.assoc _ hx _ hn _ hy,en,A.add_zero hx]⟩

/-- Every surjective internal module map is a quotient by its kernel. -/
theorem Linear.quotientByKernel (src : RightModule h R X) (tgt : RightModule h R Y) (lin : Linear h (R 0) X Y f)
    (onto : ∀ y, r y (Y 0) → ∃ x, r x (X 0) ∧ h.value f x = y) :
    QuotientModule (h:=h) R X (kernelCarrier h (X 0) (Y 1) f) Y f := by
  refine ⟨tgt,lin,onto,fun x hx y hy => ⟨fun e => ?_,?_⟩⟩
  · obtain ⟨s,hs,ex⟩ := src.difference hx hy
    have el := lin.map_add s hs y hy
    rw [← ex,e] at el
    have ey := h.value_mem lin.func hy
    have es := tgt.add_right_cancel (h.value_mem lin.func hs) tgt.zero_mem ey (el.symm.trans (tgt.zero_add _ ey).symm)
    exact ⟨s,(mem_kernelCarrier h).2 ⟨hs,es⟩,ex⟩
  · rintro ⟨s,hs,ex⟩
    obtain ⟨hs,zero⟩ := (mem_kernelCarrier h).1 hs
    rw [ex,lin.map_add _ hs _ hy,zero,tgt.zero_add _ (h.value_mem lin.func hy)]

end InternalModule
end
end Cotorsion.GBC
