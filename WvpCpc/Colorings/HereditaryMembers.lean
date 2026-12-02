import WvpCpc.Colorings.Hereditary

namespace Cotorsion.Colorings
open Set Cardinal InverseSystem.Material
universe u
noncomputable section

abbrev HPoint (θ : Cardinal.{u}) := Members (hereditarySet θ)
abbrev HPoint.val {θ : Cardinal.{u}} := memberVal (hereditarySet θ)
def HPoint.members {θ : Cardinal.{u}} (x : HPoint θ) : Set (HPoint θ) := {y | HPoint.val y ∈ HPoint.val x}

variable {θ : Cardinal.{u}}

theorem HPoint.in_hereditary (reg : θ.IsRegular) (x : HPoint θ) : HPoint.val x ∈ hereditary θ :=
  (mem_hereditarySet reg).mp (memberVal_mem _ _)

theorem HPoint.image_members (reg : θ.IsRegular) (x : HPoint θ) : HPoint.val '' x.members = (HPoint.val x).toSet := by
  ext z
  exact ⟨fun ⟨i,hi,e⟩ => e ▸ hi,fun h => by
    obtain ⟨i,hi⟩ := exists_memberVal ((hereditarySet_transitive reg).mem_trans h (memberVal_mem _ x))
    exact ⟨i,(show HPoint.val i ∈ HPoint.val x by rw [show HPoint.val i = z from hi]; exact h),hi⟩⟩

def HPoint.cut (reg : θ.IsRegular) (a : Set (HPoint θ)) (b : HPoint θ) : HPoint θ :=
  (exists_memberVal ((mem_hereditarySet reg).mpr (hereditary_subset reg (b.in_hereditary reg)
    (y := (HPoint.val b).sep (· ∈ HPoint.val '' a)) (fun _ h => (ZFSet.mem_sep.mp h).1)))).choose

theorem HPoint.val_cut (reg : θ.IsRegular) (a : Set (HPoint θ)) (b : HPoint θ) :
    HPoint.val (cut reg a b) = (HPoint.val b).sep (· ∈ HPoint.val '' a) :=
  (exists_memberVal ((mem_hereditarySet reg).mpr (hereditary_subset reg (b.in_hereditary reg)
    (y := (HPoint.val b).sep (· ∈ HPoint.val '' a)) (fun _ h => (ZFSet.mem_sep.mp h).1)))).choose_spec

theorem HPoint.members_cut (reg : θ.IsRegular) (a : Set (HPoint θ)) (b : HPoint θ) :
    (cut reg a b).members = a ∩ b.members := by
  ext z
  change HPoint.val z ∈ HPoint.val (cut reg a b) ↔ _
  rw [val_cut,ZFSet.mem_sep,HPoint.val.injective.mem_set_image]
  exact and_comm

theorem HPoint.small_preimage {μ : Cardinal.{u}} {s : Set ZFSet.{u}} (h : small μ s) : #(HPoint.val (θ := θ) ⁻¹' s) < μ := by
  obtain ⟨I,f,hi,rfl⟩ := h
  choose k hk using fun x : HPoint.val (θ := θ) ⁻¹' range f => x.prop
  have h' : Function.Injective k := fun a b he => Subtype.ext (HPoint.val.injective ((hk a).symm.trans ((congrArg f he).trans (hk b))))
  exact (mk_le_of_injective h').trans_lt hi

end
end Cotorsion.Colorings
