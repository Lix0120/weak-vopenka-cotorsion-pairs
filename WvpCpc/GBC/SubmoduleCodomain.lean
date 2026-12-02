import WvpCpc.GBC.SubmoduleRestriction

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X Y : Fields M} {S f : M}
noncomputable section

theorem Linear.corestrict (F : Linear h (R 0) X Y f) (into : ∀ x, r x (X 0) → r (h.value f x) S) :
    Linear h (R 0) X (submodule h R Y S) f := by
  refine ⟨h.IsFunction_of_values F.func into,?_,?_⟩
  · intro x hx y hy
    change _=h.bin (h.restrictBin _ S S) _ _
    rw [h.restrictBin_value _ (into _ hx) (into _ hy)]
    exact F.map_add _ hx _ hy
  · intro a ha x hx
    change _=h.bin (h.restrictBin _ (R 0) S) a (h.value f x)
    rw [h.restrictBin_value _ ha (into _ hx)]
    exact F.map_smul _ ha _ hx

theorem Closed.widen (C : Closed (h:=h) S R Y) (F : Linear h (R 0) X (submodule h R Y S) f) :
    Linear h (R 0) X Y f := by
  have mem (x : M) (hx : r x (X 0)) : r (h.value f x) S := h.value_mem F.func hx
  refine ⟨h.IsFunction_of_values F.func (fun x hx=>C.subset _ (mem x hx)),?_,?_⟩
  · intro x hx y hy
    exact (F.map_add _ hx _ hy).trans (h.restrictBin_value _ (mem _ hx) (mem _ hy))
  · intro a ha x hx
    exact (F.map_smul _ ha _ hx).trans (h.restrictBin_value _ ha (mem _ hx))

end
end Cotorsion.GBC.InternalModule
