import WvpCpc.GBC.ClassSystem
import WvpCpc.GBC.WilsonTowerCritical

namespace Cotorsion.GBC.InternalModule.OrdinalSystem
open Diagram Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} (T : OrdinalSystem h R)
noncomputable section

def row (j : M) :=
  h.table (fun p => T.map (h.second p) (h.first p)) (T.map_class h.classMap_second h.classMap_first) j j

theorem row_value {i j : M} (ij : r i j) : h.value (T.row j) i = T.map i j := by
  simp [row,h.table_val _ _ _ _ ij]

def record (i : M) := node h (T.obj i) (T.row i)

theorem record_class : h.ClassMap T.record := by
  have cr := Model.ClassMap.table h (T.map_class h.classMap_second h.classMap_first) h.classMap_id
  exact (((T.obj_class 0).pair h (T.obj_class 1)).pair h ((T.obj_class 2).pair h (T.obj_class 3))).pair h cr

/-- Continuity at κ gives a section of the bonding map from κ+1. -/
theorem section_of_projection (C : Fin 2 → Set M) (ct : T.Continuous) {κ : M} (ok : OrdinalIn r κ)
    (ne : κ ≠ h.emptySet) (lim : h.successor (h.unionSet κ) ≠ κ)
    (Y : Fields M) {j : M → M} (cj : h.ClassMap j) {q : M}
    (hq : Linear h (R 0) Y (T.obj (h.successor κ)) q)
    (mem : ∀ x, r x (T.obj κ 0) → r (j x) (Y 0))
    (add : ∀ x, r x (T.obj κ 0) → ∀ y, r y (T.obj κ 0) →
      j (h.bin (T.obj κ 2) x y) = h.bin (Y 2) (j x) (j y))
    (smul : ∀ a, r a (R 0) → ∀ x, r x (T.obj κ 0) →
      j (h.bin (T.obj κ 3) a x) = h.bin (Y 3) a (j x))
    (lower : ∀ i, r i κ → ∀ x, r x (T.obj κ 0) →
      h.value (T.map i (h.successor κ)) (h.value q (j x)) = h.value (T.map i κ) x) :
    HasSection h C R (T.obj (h.successor κ)) (T.obj κ) (T.map κ (h.successor κ)) := by
  obtain ⟨_,J,jf,ev,_⟩ := cj.onSet h (T.obj κ 0)
  have modκ := T.module κ ok
  have jl : Linear h (R 0) (T.obj κ) Y J := by
    refine ⟨h.IsFunction_of_values jf (fun x hx => ev x hx ▸ mem x hx),?_,?_⟩
    · intro x hx y hy
      rw [ev _ (h.bin_mem modκ.add_func hx hy),ev x hx,ev y hy,add x hx y hy]
    · intro a ha x hx
      rw [ev _ (h.bin_mem modκ.smul_func ha hx),ev x hx,smul a ha x hx]
  let s := h.compose J q
  have hs := Linear.compose h modκ jl hq
  have ks := (h.mem_successor κ κ).2 (Or.inl rfl)
  have os := h.successor_ordinal ok
  apply (hasSection_iff h C).2
  refine ⟨s,hs,fun x hx => ?_⟩
  have sx := h.value_mem hs.func hx
  apply ct.joint ok ne lim (h.value_mem (T.linear _ _ os (Or.inl ks)).func sx) hx
  intro i hi
  calc
    _ = h.value (T.map i (h.successor κ)) (h.value s x) := T.comp i κ _ os (Or.inl ks) (Or.inl hi) _ sx
    _ = _ := by rw [show h.value s x = _ from h.compose_value jl.func hx,ev x hx,lower i hi x hx]

end
end Cotorsion.GBC.InternalModule.OrdinalSystem
