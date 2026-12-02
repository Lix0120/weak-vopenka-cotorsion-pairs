import WvpCpc.GBC.SurjectiveMaps
import WvpCpc.GBC.KernelHistory

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X Y : Fields M} {S T f : M}
noncomputable section

theorem Closed.restrictMap (s : Closed (h:=h) S R X)
    (F : Linear h (R 0) X Y f) (into : ∀ x, r x S → r (h.value f x) T) :
    Linear h (R 0) (submodule h R X S) (submodule h R Y T) (h.restrict f S) := by
  refine ⟨h.restrict_function into,?_,?_⟩
  · intro x hx y hy
    change r x S at hx
    change r y S at hy
    change h.value (h.restrict f S) (h.bin (h.restrictBin (X 2) S S) x y) =
      h.bin (h.restrictBin (Y 2) T T) (h.value (h.restrict f S) x) (h.value (h.restrict f S) y)
    rw [h.restrictBin_value _ hx hy,h.restrict_value _ (s.add_mem _ hx _ hy),h.restrict_value _ hx,h.restrict_value _ hy,
      h.restrictBin_value _ (into _ hx) (into _ hy)]
    exact F.map_add _ (s.subset _ hx) _ (s.subset _ hy)
  · intro a ha x hx
    change r x S at hx
    change h.value (h.restrict f S) (h.bin (h.restrictBin (X 3) (R 0) S) a x)=h.bin (h.restrictBin (Y 3) (R 0) T) a (h.value (h.restrict f S) x)
    rw [h.restrictBin_value _ ha hx,h.restrict_value _ (s.smul_mem _ ha _ hx),h.restrict_value _ hx,h.restrictBin_value _ ha (into _ hx)]
    exact F.map_smul _ ha _ (s.subset _ hx)

theorem closed_whole (V : RightModule h R X) : Closed (h:=h) (X 0) R X :=
  ⟨fun _ h=>h,V.zero_mem,fun _ x _ y=>h.bin_mem V.add_func x y,fun _ a _ x=>h.bin_mem V.smul_func a x⟩

theorem submodule_fields_class {R : RingFields M} (X : Fields M) {S : M → M} (cS : h.ClassMap S) (k : Fin 4) :
    h.ClassMap (fun p => submodule h R X (S p) k) := by
  fin_cases k
  · exact cS
  · exact h.classMap_const _
  · exact h.classMap_restrictBin (h.classMap_const _) cS cS
  · exact h.classMap_restrictBin (h.classMap_const _) (h.classMap_const _) cS

end
end Cotorsion.GBC.InternalModule
