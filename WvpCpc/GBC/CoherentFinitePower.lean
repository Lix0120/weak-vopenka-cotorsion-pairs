import WvpCpc.GBC.CoherentUniversalMap

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable (N : NaturalNumbers h) {n : M} {R : RingFields M} {X Y : Fields M}

theorem finite_carrier (U : Fields M) (mn : r n N.set) {v : M} :
    r v (carrier N n U) ↔ IsFunction r n (U 0) v := by
  refine ⟨func N,fun fv => (mem_carrier N n U).2 ⟨fv,h.identity n,?_,?_⟩⟩
  · exact N.mem_words.2 ⟨n,mn,h.identity_function n⟩
  · exact fun i mi _ => (FreeModule.word_range (h.identity_function n)).2 ⟨i,mi,h.identity_value mi⟩

private def entry (p : M) := h.bin (h.first (h.first p)) (h.second p) (h.second (h.first p))
private theorem entry_class : h.ClassMap (entry (h:=h)) :=
  ((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second).apply h
    (h.classMap_first.comp h h.classMap_second)

/-- The map x ↦ (zᵢ(x))ᵢ. -/
def column (D n z : M) :=
  h.binaryTable (entry_class (h:=h)) (X:=fun _ => D) (h.classMap_const n) z

theorem column_class (D n : M) : h.ClassMap (column (h:=h) D n) :=
  h.classMap_binaryTable (entry_class (h:=h)) (h.classMap_const D) (h.classMap_const n)

theorem column_value {D z x i : M} (mx : r x D) (mi : r i n) :
    h.bin (column (h:=h) D n z) x i=h.bin z i x := by
  exact (h.binaryTable_val (X:=fun _ => D) (entry_class (h:=h)) (h.classMap_const n) mx mi).trans (by
    simp only [entry,h.first_pair,h.second_pair])

theorem column_function {D C z : M} (mem : ∀ i, r i n → ∀ x, r x D → r (h.bin z i x) C) :
    IsFunction r D (h.functions n C) (column (h:=h) D n z) := by
  apply h.binaryTable_function (X:=fun _ => D) (entry_class (h:=h)) (h.classMap_const n)
  intro x mx i mi
  simpa only [entry,h.first_pair,h.second_pair] using mem i mi x mx

theorem column_injective {D n C z w : M} (fz : IsFunction r n (h.functions D C) z)
    (fw : IsFunction r n (h.functions D C) w) (eqn : column (h:=h) D n z=column (h:=h) D n w) : z=w := by
  apply h.function_ext fz fw
  intro i mi
  apply h.function_ext (h.mem_functions.1 (h.value_mem fz mi)) (h.mem_functions.1 (h.value_mem fw mi))
  intro x mx
  exact (column_value mx mi).symm.trans ((congrArg (fun t => h.bin t x i) eqn).trans (column_value mx mi))

theorem column_linear (ringR : RingAxioms h R) (A : RightModule h R X) (B : RightModule h R Y)
    (mn : r n N.set) {z : M} (fz : IsFunction r n (homsOf (h:=h) R X Y) z) :
    Linear h (R 0) X (fields N n R Y) (column (h:=h) (X 0) n z) := by
  let P := module N B ringR (I:=n)
  have L (i : M) (mi : r i n) := mem_homs.1 (h.value_mem fz mi)
  have cf := column_function (fun i mi x mx => h.value_mem (L i mi).func mx)
  have into {x : M} (mx : r x (X 0)) := (finite_carrier N Y mn).2 (h.mem_functions.1 (h.value_mem cf mx))
  refine ⟨h.IsFunction_of_values cf (fun _ mx => into mx),?_,?_⟩
  · intro x mx y my
    have mxy := h.bin_mem A.add_func mx my
    apply h.function_ext (func N (into mxy)) (func N (h.bin_mem P.add_func (into mx) (into my)))
    intro i mi
    exact (column_value mxy mi).trans (((L i mi).map_add x mx y my).trans
      ((congrArg₂ (h.bin (Y 2)) (column_value mx mi).symm (column_value my mi).symm).trans
        (addValue N (into mx) (into my) mi).symm))
  · intro s ms x mx
    have msx := h.bin_mem A.smul_func ms mx
    apply h.function_ext (func N (into msx)) (func N (h.bin_mem P.smul_func ms (into mx)))
    intro i mi
    exact (column_value msx mi).trans (((L i mi).map_smul s ms x mx).trans
      ((congrArg (h.bin (Y 3) s) (column_value mx mi).symm).trans (smulValue N ms (into mx) mi).symm))

theorem column_surjective (ringR : RingAxioms h R) (A : RightModule h R X) (B : RightModule h R Y)
    (mn : r n N.set) {q : M} (L : Linear h (R 0) X (fields N n R Y) q) :
    ∃ z, IsFunction r n (homsOf (h:=h) R X Y) z ∧ column (h:=h) (X 0) n z=q := by
  let z := column (h:=h) n (X 0) q
  have f := column_function (fun x mx i mi => entry_mem N (h.value_mem L.func mx) mi)
  have coeff (i : M) (mi : r i n) : h.value z i=h.compose q (projection N n Y i) := by
    have P := projection_linear N ringR B mi
    apply h.function_ext (h.mem_functions.1 (h.value_mem f mi)) (h.compose_function L.func P.func)
    intro x mx
    exact (column_value mi mx).trans ((projection_value N (h.value_mem L.func mx)).symm.trans (h.compose_value L.func mx).symm)
  have fz : IsFunction r n (homsOf (h:=h) R X Y) z := h.IsFunction_of_values f (fun i mi =>
    (coeff i mi).symm ▸ mem_homs.2 (Linear.compose h A L (projection_linear N ringR B mi)))
  refine ⟨z,fz,h.function_ext (column_linear N ringR A B mn fz).func L.func (fun x mx => ?_)⟩
  apply h.function_ext (func N (h.value_mem (column_linear N ringR A B mn fz).func mx)) (func N (h.value_mem L.func mx))
  exact fun i mi => (column_value mx mi).trans (column_value mi mx)

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
