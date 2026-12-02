import WvpCpc.GBC.PresheafModule
import WvpCpc.GBC.SurjectiveMaps

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The cyclic generator δ_{H₀} of k̲ over Rκ. -/
theorem terminal_cyclic (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (base : r (completeGraph h I) S) :
    let X := (linearization N (terminal h) I S).fields
    let R := (twoElementAlgebra N I S).fields
    let d := FreeModule.basis (TwoElementRing.coefficients N) ((terminal h).basis S) (h.opair (completeGraph h I) h.emptySet)
    r d (X 0) ∧ ∀ x, r x (X 0) → ∃ a, r a (R 0) ∧ h.bin (X 3) a d = x := by
  let k := TwoElementRing.coefficients N
  let P := (terminal h).pointed I S
  let S' := injectiveMonoid h I S
  let E := linearization N (terminal h) I S
  let b : Point (r := r) P.basis := ⟨_,(terminal h).mem_basis.2 ⟨_,base,_,h.mem_upair.2 (Or.inl rfl),rfl⟩⟩
  let d := basisVector k b
  obtain ⟨f,lin,ev⟩ := E.B.left d
  let U := coefficients k S'.basis
  let A := FreeModule.module k S'.basis
  have full : Closed (h := h) U k.fields (FreeModule.fields k S'.basis) :=
    ⟨fun _ m => m,A.zero_mem,fun _ m _ n => h.bin_mem A.add_func m n,fun _ m _ n => h.bin_mem A.smul_func m n⟩
  have cl := full.image A (FreeModule.module k P.basis) lin
  refine ⟨d.2,fun x mx => ?_⟩
  have all : r x (h.image f U) := by
    apply mem_of_basis k cl ⟨x,mx⟩
    intro j _
    obtain ⟨a,ma,eq⟩ := terminal_generated sub base j.2
    let i : Point (r := r) S'.basis := ⟨a,ma⟩
    let w := basisVector k i
    have m := (S'.nonzero _).1 ma
    have md := (P.nonzero _).1 b.2
    have mj := (P.nonzero _).1 j.2
    have act : E.B.op w d = basisVector k j := by
      change E.B.op (basisVector k i) (basisVector k b) = _
      rw [← ContractedMonoidRing.vector_basis k S' i m.1,← P.vector_basis k b md.1,E.on_action]
      apply Subtype.ext
      exact (congrArg (P.elem k) eq).trans (congrArg Subtype.val (P.vector_basis k j mj.1))
    exact h.mem_image.2 ⟨w.1,w.2,(ev w).trans (congrArg Subtype.val act)⟩
  obtain ⟨a,ma,e⟩ := h.mem_image.1 all
  let v : Vector k S'.basis := ⟨a,ma⟩
  exact ⟨a,ma,(E.B.value v d).trans ((ev v).symm.trans e)⟩

end
end Cotorsion.GBC.BoundedGraph.Presheaf
