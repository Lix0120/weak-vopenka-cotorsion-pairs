import WvpCpc.GBC.CoherentEndLift

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson InternalInteger FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable (N : NaturalNumbers h) {I : M} {R : RingFields M} {U X : Fields M}
local notation "K" => Coefficients.integer N

def inclusions (I : M) (U : Fields M) := h.table _ (h.classMap_second.comp h (inclusion_class I U)) h.emptySet I
theorem inclusions_value {i : M} (mi : r i I) : h.value (inclusions (h:=h) I U) i=inclusion (h:=h) I U i := by
  simp only [inclusions,h.table_val _ _ _ _ mi,Function.comp_apply,h.second_pair]
theorem inclusions_func (ring : RingAxioms h R) (A : RightModule h R U) :
    IsFunction r I (homsOf (h:=h) R U (fields N I R U)) (inclusions (h:=h) I U) := by
  obtain ⟨_,ft,_⟩ := h.table_function (h.classMap_second.comp h (inclusion_class I U)) h.emptySet I
  exact h.IsFunction_of_values ft (fun i mi => (inclusions_value mi).symm ▸ mem_homs.2 (inclusion_linear N ring A mi))

theorem liftMap_inclusions (ring : RingAxioms h R) (A : RightModule h R U) {v : M} (mv : r v (carrier N I U)) :
    h.value (liftMap N (module N A ring (I:=I)) I (inclusions (h:=h) I U) U) v=v := by
  let D := module N A ring (I:=I)
  let inc := inclusions (h:=h) I U
  let family := familyValues (h:=h) I inc v
  have fi := inclusions_func N ring A (I:=I)
  have lin : ∀ i, r i I → Linear h (R 0) U (fields N I R U) (h.value inc i) := fun _ mi => mem_homs.1 (h.value_mem fi mi)
  have fF : IsFunction r I (carrier N I U) family := familyValues_func lin (func N mv)
  let w := weights N I (U 1) v
  have mw := weights_mem N mv
  have L := liftMap_linear N ring A D lin
  apply h.function_ext (func N (h.value_mem L.func mv)) (func N mv)
  intro j mj
  have P := projection_linear N ring A mj
  let g := single (h:=h) I (U 1) j (h.value v j)
  have mg := single_mem N A mj (entry_mem N mv mj)
  have projection_eq : ∀ i, r i I → h.value g i=h.value (projection N I U j) (h.value family i) := by
    intro i mi
    have e : h.value family i=single (h:=h) I (U 1) i (h.value v i) :=
      (familyValues_value mi).trans ((congrArg (h.value · (h.value v i)) (inclusions_value mi)).trans (inclusion_value (entry_mem N mv mi)))
    rw [projection_value N (h.value_mem fF mi),e,single_value _ mj,show g=single (h:=h) I (U 1) j (h.value v j) from rfl,single_value _ mi]
    by_cases eq : i=j
    · subst j; simp
    · simp [eq,Ne.symm eq]
  have proj := weighted_map N D.toAdditive A.toAdditive fF (func N mg) P.func P.map_add projection_eq mw
  let b := basisVector K (⟨j,mj⟩ : Point (r:=r) I)
  have co : weighted N A.toAdditive I g w=weighted N A.toAdditive I g b.1 := weighted_independent N A.toAdditive (func N mg) mw b.2 (fun i mi ne=> by
    by_cases eq : j=i
    · subst i
      have nz : h.value v j≠U 1 := fun e => ne (((single_value _ mj).trans (if_pos rfl)).trans e)
      exact (weights_cover N j mj nz).trans ((basis_val K mj).trans (if_pos rfl)).symm
    · exact (ne ((single_value _ mi).trans (if_neg eq))).elim)
  exact (projection_value N (h.value_mem L.func mv)).symm.trans ((congrArg (h.value (projection N I U j)) (liftMap_value N D mv)).trans
    (proj.symm.trans (co.trans ((weighted_basis N A.toAdditive (func N mg) mj).trans ((single_value _ mj).trans (if_pos rfl))))))

theorem liftMap_unique (ring : RingAxioms h R) (A : RightModule h R U) (B : RightModule h R X) {f g : M}
    (ff : ∀ i, r i I → Linear h (R 0) U X (h.value f i)) (G : Linear h (R 0) (fields N I R U) X g)
    (eqn : ∀ i, r i I → ∀ x, r x (U 0) → h.value g (single (h:=h) I (U 1) i x)=h.bin f i x) : g=liftMap N B I f U := by
  let D := module N A ring (I:=I)
  let inc := inclusions (h:=h) I U
  have fi := inclusions_func N ring A (I:=I)
  have lin : ∀ i, r i I → Linear h (R 0) U (fields N I R U) (h.value inc i) := fun _ mi => mem_homs.1 (h.value_mem fi mi)
  apply h.function_ext G.func (liftMap_func N B ff)
  intro v mv
  have e := weighted_map N D.toAdditive B.toAdditive (familyValues_func lin (func N mv)) (familyValues_func ff (func N mv)) G.func G.map_add (fun i mi=> by
    have inc_v : h.value (familyValues (h:=h) I inc v) i=single (h:=h) I (U 1) i (h.value v i) :=
      (familyValues_value mi).trans ((congrArg (h.value · (h.value v i)) (inclusions_value mi)).trans (inclusion_value (entry_mem N mv mi)))
    exact (familyValues_value mi).trans ((eqn i mi _ (entry_mem N mv mi)).symm.trans (congrArg (h.value g) inc_v.symm))) (weights_mem N mv)
  exact (congrArg (h.value g) ((liftMap_inclusions N ring A mv).symm.trans (liftMap_value N D mv))).trans
    (e.symm.trans (liftMap_value N B mv).symm)

/-- The coproduct of copies of a right module indexed by a set in the model. -/
theorem existsUnique_lift (ring : RingAxioms h R) (A : RightModule h R U) (B : RightModule h R X) {f : M}
    (ff : IsFunction r I (homsOf (h:=h) R U X) f) :
    ∃! g, Linear h (R 0) (fields N I R U) X g ∧
      ∀ i, r i I → h.compose (inclusion (h:=h) I U i) g=h.value f i := by
  have F : ∀ i, r i I → Linear h (R 0) U X (h.value f i) := fun _ mi => mem_homs.1 (h.value_mem ff mi)
  let L := liftMap N B I f U
  have lin := liftMap_linear N ring A B F
  refine ⟨L,⟨lin,fun i mi => ?_⟩,fun g ⟨G,eq⟩ => liftMap_unique N ring A B F G (fun i mi x mx => ?_)⟩
  · have J := inclusion_linear N ring A mi
    apply h.function_ext (h.compose_function J.func lin.func) (F i mi).func
    exact fun x mx => (h.compose_value J.func mx).trans ((congrArg (h.value L) (inclusion_value mx)).trans (liftMap_single N A B F mi mx))
  · exact (congrArg (h.value g) (inclusion_value mx).symm).trans ((h.compose_value (inclusion_linear N ring A mi).func mx).symm.trans
      (congrArg (h.value · x) (eq i mi)))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
