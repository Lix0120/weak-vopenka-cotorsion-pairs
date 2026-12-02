import WvpCpc.GBC.BinaryTables
import WvpCpc.GBC.InternalAlgebra

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

private def rightProduct (R : RingFields M) (p : M) := h.bin (R 4) (h.second p) (h.second (h.first p))

private theorem rightProduct_class (R : RingFields M) : h.ClassMap (rightProduct h R) :=
  ((h.classMap_const (R 4)).apply h h.classMap_second).apply h (h.classMap_first.comp h h.classMap_second)

/-- The right regular module R_R with scalar table (s,x) ↦ xs. -/
def rightRegular (R : RingFields M) : Fields M := ![R 0,R 1,R 3,
  h.binaryTable (rightProduct_class h R) (X:=fun _ => R 0) (h.classMap_const (R 0)) h.emptySet]

theorem rightRegular_mul {R : RingFields M} {s x : M} (ms : r s (R 0)) (mx : r x (R 0)) :
    h.bin (rightRegular h R 3) s x=h.bin (R 4) x s := by
  change h.bin (h.binaryTable (rightProduct_class h R) (X:=fun _ => R 0) (h.classMap_const (R 0)) h.emptySet) s x=_
  rw [h.binaryTable_val _ _ ms mx]
  simp only [rightProduct,h.first_pair,h.second_pair]

theorem rightRegular_module {R : RingFields M} (hr : RingAxioms h R) : RightModule h R (rightRegular h R) := by
  have funR : IsFunction r (R 0) (h.functions (R 0) (R 0)) (rightRegular h R 3) := by
    apply h.binaryTable_function (X:=fun _ => R 0) (rightProduct_class h R) (h.classMap_const (R 0))
    intro a ma b mb
    simpa only [rightProduct,h.first_pair,h.second_pair] using h.bin_mem hr.mul_func mb ma
  refine ⟨hr.toAdditive,funR,fun x mx => (rightRegular_mul h hr.one_mem mx).trans (hr.mul_one x mx),?_,?_,?_,?_,?_⟩
  · intro a ma b mb x mx
    rw [rightRegular_mul h (h.bin_mem hr.mul_func mb ma) mx,rightRegular_mul h mb mx,
      rightRegular_mul h ma (h.bin_mem hr.mul_func mx mb)]
    exact (hr.mul_assoc x mx b mb a ma).symm
  · intro a ma x mx y my
    change h.bin (rightRegular h R 3) a (h.bin (R 3) x y)=h.bin (R 3) _ _
    rw [rightRegular_mul h ma (h.bin_mem hr.add_func mx my),rightRegular_mul h ma mx,rightRegular_mul h ma my]
    exact hr.right_distrib x mx y my a ma
  · intro a ma
    change h.bin (rightRegular h R 3) a (R 1)=R 1
    rw [rightRegular_mul h ma hr.zero_mem]
    apply hr.cancel_idempotent (h.bin_mem hr.mul_func hr.zero_mem ma)
    rw [← hr.right_distrib _ hr.zero_mem _ hr.zero_mem a ma,hr.zero_add _ hr.zero_mem]
  · intro a ma b mb x mx
    rw [rightRegular_mul h (h.bin_mem hr.add_func ma mb) mx,rightRegular_mul h ma mx,rightRegular_mul h mb mx]
    exact hr.left_distrib x mx a ma b mb
  · intro x mx
    rw [rightRegular_mul h hr.zero_mem mx]
    apply hr.cancel_idempotent (h.bin_mem hr.mul_func mx hr.zero_mem)
    rw [← hr.left_distrib x mx _ hr.zero_mem _ hr.zero_mem,hr.zero_add _ hr.zero_mem]

theorem rightRegular_hom_value {R : RingFields M} (hr : RingAxioms h R) {X : Fields M} {f : M}
    (lin : Linear h (R 0) (rightRegular h R) X f) {s : M} (ms : r s (R 0)) :
    h.value f s=h.bin (X 3) s (h.value f (R 2)) := by
  have e : h.bin (rightRegular h R 3) s (R 2)=s := (rightRegular_mul h ms hr.one_mem).trans (hr.one_mul s ms)
  simpa only [e] using lin.map_smul s ms _ hr.one_mem

/-- Evaluation at 1 identifies Hom_R(R,X) with X. -/
theorem rightRegular_hom {R : RingFields M} (hr : RingAxioms h R) {X : Fields M} (mX : RightModule h R X)
    {x : M} (mx : r x (X 0)) :
    ∃! f, Linear h (R 0) (rightRegular h R) X f ∧ h.value f (R 2)=x := by
  let a (s : M) := h.bin (X 3) s x
  have ca : h.ClassMap a := ((h.classMap_const (X 3)).apply h h.classMap_id).apply h (h.classMap_const x)
  obtain ⟨_,f,ft,ev,_⟩ := ca.onSet h (R 0)
  have value (s : M) (ms : r s (R 0)) : h.value f s=h.bin (X 3) s x := ev s ms
  have lf : Linear h (R 0) (rightRegular h R) X f := by
    refine ⟨h.IsFunction_of_values ft (fun s ms => (value s ms).symm ▸ h.bin_mem mX.smul_func ms mx),?_,?_⟩
    · intro s ms t mt
      change h.value f (h.bin (R 3) s t)=_
      rw [value _ (h.bin_mem hr.add_func ms mt),value s ms,value t mt]
      exact mX.add_smul s ms t mt x mx
    · intro s ms t mt
      rw [rightRegular_mul h ms mt,value _ (h.bin_mem hr.mul_func mt ms),value t mt]
      exact mX.mul_smul s ms t mt x mx
  refine ⟨f,⟨lf,(value _ hr.one_mem).trans (mX.one_smul x mx)⟩,?_⟩
  rintro g ⟨lg,one⟩
  apply h.function_ext lg.func lf.func
  intro s ms
  have ringmul : h.bin (rightRegular h R 3) s (R 2)=s := (rightRegular_mul h ms hr.one_mem).trans (hr.one_mul s ms)
  have eq := lg.map_smul s ms (R 2) hr.one_mem
  simpa only [ringmul,one,value s ms] using eq

end
end Cotorsion.GBC.InternalModule
