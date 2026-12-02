import WvpCpc.GBC.CoherentRows
import WvpCpc.GBC.SubmoduleCodomain

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable (N : NaturalNumbers h) {R : RingFields M} {U : Fields M}

/-- The kernel of every row Sⁿ → S is a principal right submodule. -/
theorem relations_principal (ringR : RingAxioms h R) (mU : RightModule h R U) {κ n p : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (small : CardLE h (U 0) κ) (mn : r n N.set) :
    let G := fields N (h.powerSet κ) R U
    let S := ring (h:=h) R G
    let D := fields N n S (rightRegular h S)
    Linear h (S 0) D (rightRegular h S) p →
      ∃ y, r y (D 0) ∧ ∀ z, r z (D 0) → (h.value p z=S 1 ↔ ∃ s, r s (S 0) ∧ h.bin (D 3) s y=z) := by
  dsimp only
  let G := fields N (h.powerSet κ) R U
  let S := ring (h:=h) R G
  let D := fields N n S (rightRegular h S)
  let V := fields N n R G
  have mG := module N mU ringR (I:=h.powerSet κ)
  have mS := rightRegular_module h (ring_axioms mG)
  have mD := module N mS (ring_axioms mG) (I:=n)
  have mV := module N mG ringR (I:=n)
  intro P
  obtain ⟨f,F,rep⟩ := represents_row N ringR mG mn P
  let K := kernel h R V G f
  have cl := kernel_closed h mV mG F
  have sub : SubsetOf r (K 0) (h.functions n (G 0)) :=
    fun _ mx => h.mem_functions.2 (func N (cl.subset _ mx))
  obtain ⟨q,Q,fac⟩ := universal_map_of_finite_power N ringR mU (kernel_module h ringR mV mG F) ok inf small mn sub
  have QV := cl.widen Q
  obtain ⟨y,fy,cy⟩ := column_surjective N ringR mG mG mn QV
  have my : r y (D 0) := (finite_carrier N (rightRegular h S) mn).2 fy
  have zero : h.value p y=S 1 := by
    rw [rep y my,cy]
    apply h.function_ext (h.compose_function QV.func F.func) (zero_linear h mG mG).func
    intro x mx
    exact (h.compose_value QV.func mx).trans (((mem_kernelCarrier h).1 (h.value_mem Q.func mx)).2.trans (constantMap_value h _ mx).symm)
  refine ⟨y,my,fun z mz => ⟨fun hz => ?_,?_⟩⟩
  · have L := column_linear N ringR mG mG mn (func N mz)
    have Lk : Linear h (R 0) G K (column (h:=h) (G 0) n z) := L.corestrict (fun x mx =>
      (mem_kernelCarrier h).2 ⟨h.value_mem L.func mx,(h.compose_value L.func mx).symm.trans
        ((congrArg (h.value · x) ((rep z mz).symm.trans hz)).trans (constantMap_value h _ mx))⟩)
    obtain ⟨s,T,e⟩ := fac _ Lk
    have ms : r s (S 0) := mem_homs.2 T
    refine ⟨s,ms,h.function_ext (func N (h.bin_mem mD.smul_func ms my)) (func N mz) (fun i mi => ?_)⟩
    have yi := entry_mem N my mi
    have zi := entry_mem N mz mi
    refine (smulValue N ms my mi).trans ((rightRegular_mul h (R:=S) ms yi).trans ((multiplication_eq yi ms).trans ?_))
    apply h.function_ext (h.compose_function T.func (mem_homs.1 yi).func) (mem_homs.1 zi).func
    intro x mx
    have sx := h.value_mem T.func mx
    calc
      _ = h.bin y i (h.value s x) := h.compose_value T.func mx
      _ = h.bin q (h.value s x) i := (column_value sx mi).symm.trans (congrArg (fun t => h.bin t (h.value s x) i) cy)
      _ = h.bin (h.compose s q) x i := congrArg (h.value · i) (h.compose_value T.func mx).symm
      _ = h.bin z i x := (congrArg (fun t => h.bin t x i) e).trans (column_value mx mi)
  · rintro ⟨s,ms,rfl⟩
    exact (P.map_smul s ms y my).trans ((congrArg (h.bin (rightRegular h S 3) s) zero).trans (mS.smul_zero s ms))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
