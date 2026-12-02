import WvpCpc.GBC.ExtensionCodes

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {Y : M → Fields M} {C : M} {T : Fields M}

/-- The union operations satisfy the module laws, since every three elements are in one stage. -/
theorem RightModule.of_union (ring : RingAxioms h R) (mod : ∀ i, r i C → RightModule h R (Y i))
    (sub : ∀ i, r i C → IsSubmodule h R (Y i) T)
    (one : ∀ x, r x (T 0) → ∃ i, r i C ∧ r x (Y i 0))
    (three : ∀ x, r x (T 0) → ∀ y, r y (T 0) → ∀ z, r z (T 0) → ∃ i, r i C ∧ r x (Y i 0) ∧ r y (Y i 0) ∧ r z (Y i 0))
    (n : ∃ i, r i C) (add : IsFunction r (T 0) (h.functions (T 0) (T 0)) (T 2))
    (smul : IsFunction r (R 0) (h.functions (T 0) (T 0)) (T 3)) : RightModule h R T := by
  obtain ⟨i,hi⟩ := n
  refine ⟨⟨(sub i hi).zero ▸ (sub i hi).subset _ (mod i hi).zero_mem,add,?_,?_,?_,?_⟩,smul,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy z hz
    obtain ⟨k,hk,sx,sy,sz⟩ := three _ hx _ hy _ hz
    let p := sub k hk
    let A := mod k hk
    rw [← p.add _ sx _ sy,← p.add _ (h.bin_mem A.add_func sx sy) _ sz,← p.add _ sy _ sz,← p.add _ sx _ (h.bin_mem A.add_func sy sz),A.assoc _ sx _ sy _ sz]
  · intro x hx
    obtain ⟨k,hk,sx⟩ := one _ hx
    let p := sub k hk
    let A := mod k hk
    rw [← p.zero,← p.add _ A.zero_mem _ sx,A.zero_add _ sx]
  · intro x hx
    obtain ⟨k,hk,sx⟩ := one _ hx
    obtain ⟨y,sy,eqn⟩ := (mod k hk).inverse _ sx
    exact ⟨y,(sub k hk).subset _ sy,((sub k hk).add _ sy _ sx).symm.trans (eqn.trans (sub k hk).zero)⟩
  · intro x hx y hy
    obtain ⟨k,hk,sx,sy,_⟩ := three _ hx _ hy _ hx
    let p := sub k hk
    rw [← p.add _ sx _ sy,← p.add _ sy _ sx,(mod k hk).comm _ sx _ sy]
  · intro x hx
    obtain ⟨k,hk,sx⟩ := one _ hx
    exact ((sub k hk).smul _ ring.one_mem _ sx).symm.trans ((mod k hk).one_smul _ sx)
  · intro a ha b hb x hx
    obtain ⟨k,hk,sx⟩ := one _ hx
    let p := sub k hk
    let A := mod k hk
    rw [← p.smul _ hb _ sx,← p.smul _ ha _ (h.bin_mem A.smul_func hb sx),← p.smul _ (h.bin_mem ring.mul_func hb ha) _ sx,A.mul_smul _ ha _ hb _ sx]
  · intro a ha x hx y hy
    obtain ⟨k,hk,sx,sy,_⟩ := three _ hx _ hy _ hx
    let p := sub k hk
    let A := mod k hk
    rw [← p.add _ sx _ sy,← p.smul _ ha _ (h.bin_mem A.add_func sx sy),← p.smul _ ha _ sx,← p.smul _ ha _ sy,
      ← p.add _ (h.bin_mem A.smul_func ha sx) _ (h.bin_mem A.smul_func ha sy),A.smul_add _ ha _ sx _ sy]
  · intro a ha
    let p := sub i hi
    let A := mod i hi
    rw [← p.zero,← p.smul _ ha _ A.zero_mem,A.smul_zero _ ha]
  · intro a ha b hb x hx
    obtain ⟨k,hk,sx⟩ := one _ hx
    let p := sub k hk
    let A := mod k hk
    rw [← p.smul _ (h.bin_mem ring.add_func ha hb) _ sx,← p.smul _ ha _ sx,← p.smul _ hb _ sx,
      ← p.add _ (h.bin_mem A.smul_func ha sx) _ (h.bin_mem A.smul_func hb sx),A.add_smul _ ha _ hb _ sx]
  · intro x hx
    obtain ⟨k,hk,sx⟩ := one _ hx
    let p := sub k hk
    rw [← p.zero,← p.smul _ ring.zero_mem _ sx,(mod k hk).zero_smul _ sx]

end Cotorsion.GBC.InternalModule
