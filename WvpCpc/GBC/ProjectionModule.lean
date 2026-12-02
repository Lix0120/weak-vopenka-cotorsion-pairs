import WvpCpc.GBC.InternalAlgebra

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X Y : Fields M} {f : M}

/-- A surjective linear map transports the right-module equations to the codomain. -/
theorem RightModule.of_projection (ring : RingAxioms h R) (src : RightModule h R X)
    (lin : Linear h (R 0) X Y f) (onto : ∀ y, r y (Y 0) → ∃ x, r x (X 0) ∧ h.value f x = y)
    (zero : h.value f (X 1) = Y 1) (add : IsFunction r (Y 0) (h.functions (Y 0) (Y 0)) (Y 2))
    (smul : IsFunction r (R 0) (h.functions (Y 0) (Y 0)) (Y 3)) : RightModule h R Y := by
  refine ⟨⟨zero ▸ h.value_mem lin.func src.zero_mem,add,?_,?_,?_,?_⟩,smul,?_,?_,?_,?_,?_,?_⟩
  · intro a ha b hb c hc
    obtain ⟨x,hx,rfl⟩ := onto a ha
    obtain ⟨y,hy,rfl⟩ := onto b hb
    obtain ⟨z,hz,rfl⟩ := onto c hc
    rw [← lin.map_add _ hx _ hy,← lin.map_add _ (h.bin_mem src.add_func hx hy) _ hz,
      ← lin.map_add _ hy _ hz,← lin.map_add _ hx _ (h.bin_mem src.add_func hy hz),src.assoc _ hx _ hy _ hz]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := onto a ha
    rw [← zero,← lin.map_add _ src.zero_mem _ hx,src.zero_add _ hx]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := onto a ha
    obtain ⟨y,hy,e⟩ := src.inverse x hx
    exact ⟨h.value f y,h.value_mem lin.func hy,(lin.map_add _ hy _ hx).symm.trans ((congrArg _ e).trans zero)⟩
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := onto a ha
    obtain ⟨y,hy,rfl⟩ := onto b hb
    rw [← lin.map_add _ hx _ hy,← lin.map_add _ hy _ hx,src.comm _ hx _ hy]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := onto a ha
    rw [← lin.map_smul _ ring.one_mem _ hx,src.one_smul _ hx]
  · intro a ha b hb x hx
    obtain ⟨z,hz,rfl⟩ := onto x hx
    rw [← lin.map_smul _ (h.bin_mem ring.mul_func hb ha) _ hz,← lin.map_smul _ hb _ hz,
      ← lin.map_smul _ ha _ (h.bin_mem src.smul_func hb hz),src.mul_smul _ ha _ hb _ hz]
  · intro a ha x hx y hy
    obtain ⟨z,hz,rfl⟩ := onto x hx
    obtain ⟨t,ht,rfl⟩ := onto y hy
    rw [← lin.map_add _ hz _ ht,← lin.map_smul _ ha _ (h.bin_mem src.add_func hz ht),← lin.map_smul _ ha _ hz,← lin.map_smul _ ha _ ht,
      ← lin.map_add _ (h.bin_mem src.smul_func ha hz) _ (h.bin_mem src.smul_func ha ht),src.smul_add _ ha _ hz _ ht]
  · intro a ha
    rw [← zero,← lin.map_smul _ ha _ src.zero_mem,src.smul_zero _ ha]
  · intro a ha b hb x hx
    obtain ⟨y,hy,rfl⟩ := onto x hx
    rw [← lin.map_smul _ (h.bin_mem ring.add_func ha hb) _ hy,← lin.map_smul _ ha _ hy,← lin.map_smul _ hb _ hy,
      ← lin.map_add _ (h.bin_mem src.smul_func ha hy) _ (h.bin_mem src.smul_func hb hy),src.add_smul _ ha _ hb _ hy]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := onto x hx
    rw [← lin.map_smul _ ring.zero_mem _ hy,src.zero_smul _ hy,zero]

end Cotorsion.GBC.InternalModule
