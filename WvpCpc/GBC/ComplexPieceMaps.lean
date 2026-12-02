import WvpCpc.GBC.ComplexClassCodes

namespace Cotorsion.GBC.InternalModule.Complex.Pieces
open CategoryTheory
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable (A : RingAxioms h R) {X Y : Fields M} (B : RightModule h (TriangularRing.fields (h:=h) R) X)
variable (C : RightModule h (TriangularRing.fields (h:=h) R) Y) {f : M}
variable (F : Linear h (TriangularRing.fields (h:=h) R 0) X Y f)

def restrictMap (X : Fields M) (i : Fin 3) (f : M) := h.restrict f (carrier A X i)

include F in
theorem restrict_mem {i : Fin 3} {x : M} (mx : r x (carrier A X i)) : r (h.value f x) (carrier A Y i) := by
  obtain ⟨m,e⟩ := (mem_carrier A).1 mx
  exact (mem_carrier A).2 ⟨h.value_mem F.func m,(F.map_smul _ ((triangularPresentation A).mem (unitMatrix A i)) _ m).symm.trans (congrArg (h.value f) e)⟩

include B F in
theorem restrict_linear (i : Fin 3) : Linear h (R 0) (fields A X i) (fields A Y i) (restrictMap A X i f) := by
  have D := module A B i
  refine ⟨h.restrict_function (fun _ mx=>restrict_mem A F mx),?_,?_⟩
  · intro x mx y my
    have addX : h.bin (fields A X i 2) x y=h.bin (X 2) x y := h.restrictBin_value _ mx my
    have addY : h.bin (fields A Y i 2) (h.value f x) (h.value f y)=h.bin (Y 2) (h.value f x) (h.value f y) := h.restrictBin_value _ (restrict_mem A F mx) (restrict_mem A F my)
    exact (h.restrict_value _ (h.bin_mem D.add_func mx my)).trans ((congrArg (h.value f) addX).trans ((F.map_add _ ((mem_carrier A).1 mx).1 _ ((mem_carrier A).1 my).1).trans (addY.symm.trans (congrArg₂ (h.bin (fields A Y i 2)) (h.restrict_value f mx).symm (h.restrict_value f my).symm))))
  · intro s ms x mx
    have d := (diagCode_eq A ⟨s,ms⟩).symm ▸ (triangularPresentation A).mem (Triangular.diag ⟨s,ms⟩)
    exact (h.restrict_value _ (h.bin_mem D.smul_func ms mx)).trans ((congrArg (h.value f) (scale_value A ms mx)).trans
      ((F.map_smul _ d _ ((mem_carrier A).1 mx).1).trans ((scale_value A ms (restrict_mem A F mx)).symm.trans (congrArg (h.bin (fields A Y i 3) s) (h.restrict_value f mx).symm))))

include F in
private theorem commute {i j : Fin 3} {e : Triangular A.Elements} (D : Linear h (R 0) (fields A X i) (fields A X j) (differential A X i e))
    {x : M} (mx : r x (carrier A X i)) : h.value (differential A Y i e) (h.value (restrictMap A X i f) x)=h.value (restrictMap A X j f) (h.value (differential A X i e) x) := by
  have m := restrict_mem A F mx
  have md : r (h.value (differential A X i e) x) (carrier A X j) := h.value_mem D.func mx
  simp only [restrictMap,h.restrict_value f mx,h.restrict_value f md]
  simp only [differential,h.restrict_value _ mx,h.restrict_value _ m]
  exact (F.map_smul _ ((triangularPresentation A).mem e) _ ((mem_carrier A).1 mx).1).symm

def map : Hom (complex A B) (complex A C) where
  map i := restrictMap A X i f
  linear i := by fin_cases i <;> apply restrict_linear A B F
  comm₁₂ _ mx := commute A F (complex A B).lf mx
  comm₂₃ _ mx := commute A F (complex A B).lg mx

theorem restrictMap_class {X : M → Fields M} {f : M → M} (cx : ∀ i, h.ClassMap (fun p => X p i)) (cf : h.ClassMap f) (i : Fin 3) :
    h.ClassMap (fun p => restrictMap A (X p) i (f p)) := h.classMap_restrict cf (carrier_class A cx i)

end
end Cotorsion.GBC.InternalModule.Complex.Pieces
