import WvpCpc.GBC.CoherentEndSums

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson InternalInteger FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable (N : NaturalNumbers h) {I : M} {R : RingFields M} {U X : Fields M}
local notation "K" => Coefficients.integer N

theorem liftMap_linear (ring : RingAxioms h R) (A : RightModule h R U) (B : RightModule h R X) {f : M}
    (ff : ∀ i, r i I → Linear h (R 0) U X (h.value f i)) : Linear h (R 0) (fields N I R U) X (liftMap N B I f U) := by
  let D := module N A ring (I:=I)
  have formula {v w : M} (mv : r v (carrier N I U)) (mw : r w (coefficients K I)) (cv : Covers N I (U 1) v w) :=
    (liftMap_value N B mv).trans (liftValue_weight N A B ff mv mw cv)
  refine ⟨liftMap_func N B ff,?_,?_⟩
  · intro v mv u mu
    obtain ⟨w,mw,cv,cu⟩ := common_weights N mv mu
    let o := h.bin (fields N I R U 2) v u
    have mo : r o (carrier N I U) := h.bin_mem D.add_func mv mu
    have co : Covers N I (U 1) o w := by
      intro i mi ne
      by_cases nv : h.value v i=U 1
      · apply cu i mi
        exact fun nu => ne ((addValue N mv mu mi).trans ((congrArg₂ (h.bin (U 2)) nv nu).trans (A.zero_add _ A.zero_mem)))
      · exact cv i mi nv
    refine (formula mo mw co).trans ((weighted_add N B.toAdditive (familyValues_func ff (func N mv))
      (familyValues_func ff (func N mu)) (familyValues_func ff (func N mo)) (fun i mi => ?_) mw).trans
      (congrArg₂ (h.bin (X 2)) (formula mv mw cv).symm (formula mu mw cu).symm))
    exact (familyValues_value mi).trans ((congrArg (h.value (h.value f i)) (addValue N mv mu mi)).trans (((ff i mi).map_add _ (entry_mem N mv mi) _ (entry_mem N mu mi)).trans
      (congrArg₂ (h.bin (X 2)) (familyValues_value mi).symm (familyValues_value mi).symm)))
  · intro s ms v mv
    let w := weights N I (U 1) v
    let o := h.bin (fields N I R U 3) s v
    have mo : r o (carrier N I U) := h.bin_mem D.smul_func ms mv
    have mw := weights_mem N mv
    have co : Covers N I (U 1) o w := fun i mi no => weights_cover N i mi (fun e =>
      no ((smulValue N ms mv mi).trans ((congrArg (h.bin (U 3) s) e).trans (A.smul_zero _ ms))))
    have hg := h.mem_functions.1 (h.value_mem B.smul_func ms)
    refine (formula mo mw co).trans ((weighted_map N B.toAdditive B.toAdditive (familyValues_func ff (func N mv))
      (familyValues_func ff (func N mo)) hg (B.smul_add _ ms) (fun i mi => ?_) mw).trans
      (congrArg (h.bin (X 3) s) (liftMap_value N B mv).symm))
    exact (familyValues_value mi).trans ((congrArg (h.value (h.value f i)) (smulValue N ms mv mi)).trans (((ff i mi).map_smul _ ms _ (entry_mem N mv mi)).trans
      (congrArg (h.bin (X 3) s) (familyValues_value mi).symm)))

theorem liftMap_single (A : RightModule h R U) (B : RightModule h R X) {f i x : M}
    (ff : ∀ j, r j I → Linear h (R 0) U X (h.value f j)) (mi : r i I) (mx : r x (U 0)) :
    h.value (liftMap N B I f U) (single (h:=h) I (U 1) i x)=h.bin f i x := by
  have m := single_mem N A mi mx
  let b := basisVector K (⟨i,mi⟩ : Point (r:=r) I)
  have cover : Covers N I (U 1) (single (h:=h) I (U 1) i x) b.1 := by
    intro j mj ne
    by_cases eq : i=j
    · exact (basis_val K mj).trans (if_pos eq)
    · exact (ne ((single_value _ mj).trans (if_neg eq))).elim
  exact (liftMap_value N B m).trans ((liftValue_weight N A B ff m b.2 cover).trans
    ((weighted_basis N B.toAdditive (familyValues_func ff (func N m)) mi).trans ((familyValues_value mi).trans
      (congrArg (h.value (h.value f i)) ((single_value _ mi).trans (if_pos rfl))))))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
