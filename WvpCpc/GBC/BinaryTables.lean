import WvpCpc.GBC.KernelHistory

namespace Cotorsion.GBC.Model
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
variable {v X Y : M → M} (cv : h.ClassMap v) (cX : h.ClassMap X) (cY : h.ClassMap Y)
private def inner (q : M) := h.table v cv q (Y (h.first q))
include cY in
private theorem inner_class : h.ClassMap (inner h cv (Y:=Y)) := cv.table h (h.classMap_first.comp h cY)

/-- An internal table of binary operations with a variable set parameter. -/
def binaryTable (i : M) := h.table (inner h cv (Y:=Y)) (inner_class h cv cY) i (X i)

include cX in
theorem classMap_binaryTable : h.ClassMap (binaryTable h cv (X:=X) cY) := (inner_class h cv cY).table h cX

theorem binaryTable_val {i x y : M} (hx : r x (X i)) (hy : r y (Y i)) :
    h.bin (binaryTable h cv (X:=X) cY i) x y = v (h.opair (h.opair i x) y) := by
  simp only [bin,binaryTable,h.table_val _ _ _ _ hx,inner,h.first_pair,h.table_val _ _ _ _ hy]

theorem binaryTable_function {i Z : M} (mem : ∀ x, r x (X i) → ∀ y, r y (Y i) → r (v (h.opair (h.opair i x) y)) Z) :
    IsFunction r (X i) (h.functions (Y i) Z) (binaryTable h cv (X:=X) cY i) := by
  obtain ⟨_,ft,et⟩ := h.table_function (inner_class h cv cY) i (X i)
  refine h.IsFunction_of_values ft (fun x hx => h.mem_functions.2 ?_)
  rw [binaryTable,et x hx,inner,h.first_pair]
  obtain ⟨_,fy,ey⟩ := h.table_function cv (h.opair i x) (Y i)
  exact h.IsFunction_of_values fy (fun y hy => ey y hy ▸ mem x hx y hy)

end
end Cotorsion.GBC.Model
