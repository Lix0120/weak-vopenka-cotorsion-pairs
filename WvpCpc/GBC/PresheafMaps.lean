import WvpCpc.GBC.PresheafAugmentation
import WvpCpc.GBC.FreeModuleInjections
import WvpCpc.GBC.PointedEvaluation

namespace Cotorsion.GBC.InternalModule.PointedRightAction.Extension
open FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {S : MaterialMonoidWithZero h} {P : PointedRightAction S} {k : Coefficients h}
noncomputable section

/-- Two bilinear extensions of the same pointed action give the same internal action table. -/
theorem fields_unique (E D : P.Extension k) : E.fields = D.fields := by
  have agree (i : Point (r := r) S.basis) (j : Point (r := r) P.basis) :
      E.B.op (basisVector k i) (basisVector k j) = D.B.op (basisVector k i) (basisVector k j) := by
    have mi := ((S.nonzero _).1 i.2).1
    have mj := ((P.nonzero _).1 j.2).1
    rw [←ContractedMonoidRing.vector_basis k S i mi,←P.vector_basis k j mj,E.on_action,D.on_action]
  have op (a : Vector k S.basis) (x : Vector k P.basis) : E.B.op a x = D.B.op a x := by
    apply LinearMap.congr_fun ((E.B.left x).ext k (D.B.left x) ?_) a
    intro i
    exact LinearMap.congr_fun ((E.B.right _).ext k (D.B.right _) (agree i)) x
  have eq : E.B.table = D.B.table := by
    apply h.function_ext E.B.func D.B.func
    intro a ha
    apply h.function_ext (h.mem_functions.1 (h.value_mem E.B.func ha)) (h.mem_functions.1 (h.value_mem D.B.func ha))
    intro x hx
    exact (E.B.value ⟨a,ha⟩ ⟨x,hx⟩).trans ((congrArg Subtype.val (op ⟨a,ha⟩ ⟨x,hx⟩)).trans (D.B.value ⟨a,ha⟩ ⟨x,hx⟩).symm)
  unfold fields
  rw [eq]

end
end Cotorsion.GBC.InternalModule.PointedRightAction.Extension

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {F G : Presheaf h} (f : Hom F G)
noncomputable section

def Hom.basisMap (S : M) :=
  h.table (f.onGenerator ∘ h.second) (h.classMap_second.comp h f.generator_class) h.emptySet (F.basis S)

theorem Hom.basisMap_value {S x : M} (hx : r x (F.basis S)) : h.value (f.basisMap S) x = f.onGenerator x := by
  simp only [Hom.basisMap,h.table_val _ _ _ _ hx,Function.comp_apply,h.second_pair]

theorem Hom.basisMap_function {I S : M} (sub : SubsetOf r S (objects h I)) :
    IsFunction r (F.basis S) (G.basis S) (f.basisMap S) := by
  obtain ⟨_,ft,_⟩ := h.table_function (h.classMap_second.comp h f.generator_class) h.emptySet (F.basis S)
  apply h.IsFunction_of_values ft
  intro x hx
  change r (h.value (f.basisMap S) x) (G.basis S)
  rw [f.basisMap_value hx]
  obtain ⟨C,hC,z,hz,rfl⟩ := F.mem_basis.1 hx
  rw [f.on_pair]
  exact G.mem_basis.2 ⟨C,hC,_,f.mem C ((mem_objects h).1 (sub _ hC)).2 z hz,rfl⟩

def Hom.moduleMap (N : NaturalNumbers h) (S : M) :=
  FreeModule.map (TwoElementRing.coefficients N) (F.basis S) (G.basis S) (f.basisMap S)

theorem Hom.map_generator (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I)) {x : M} (hx : r x (F.basis S)) :
    h.value (f.moduleMap N S) (FreeModule.basis (TwoElementRing.coefficients N) (F.basis S) x) =
      FreeModule.basis (TwoElementRing.coefficients N) (G.basis S) (f.onGenerator x) :=
  (map_basis _ (f.basisMap_function sub) hx).trans (congrArg _ (f.basisMap_value hx))

theorem Hom.moduleMap_linear (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I)) :
    Linear h ((twoElementAlgebra N I S).fields 0) (linearization N F I S).fields
      (linearization N G I S).fields (f.moduleMap N S) := by
  let k := TwoElementRing.coefficients N
  let P := F.pointed I S
  let Q := G.pointed I S
  obtain ⟨g,lg,val⟩ := f.linear N sub
  have Gk := (linearization N F I S).coefficient_linear k (linearization N G I S) (twoElementAlgebra N I S) lg
  have H := map_linear k (f.basisMap_function sub)
  have eq : f.moduleMap N S = g := by
    apply h.function_ext H.func lg.func
    intro x hx
    apply linear_eq_of_support k (FreeModule.module k Q.basis) H Gk ⟨x,hx⟩
    intro i _
    let j : Point (r := r) Q.basis := ⟨_,(f.basisMap_value i.2) ▸ h.value_mem (f.basisMap_function sub) i.2⟩
    have mi := ((P.nonzero _).1 i.2).1
    have mj := ((Q.nonzero _).1 j.2).1
    exact (f.map_generator N sub i.2).trans (((congrArg (h.value g) (congrArg Subtype.val (P.vector_basis k i mi)).symm).trans
      ((val i.1 mi).trans (congrArg Subtype.val (Q.vector_basis k j mj)))).symm)
  exact eq ▸ lg

theorem inclusion_injective (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (T : ReverseGraphSystem h) {i : M} (oi : OrdinalIn r i) :
    Injection h ((linearization N (injections _ (T.graph i oi)) I S).fields 0)
      ((linearization N (stage T I oi) I S).fields 0) ((inclusion T I oi).moduleMap N S) := by
  let F := injections (h := h) _ (T.graph i oi)
  let inc := inclusion T I oi
  apply map_injection
  refine ⟨inc.basisMap_function sub,?_⟩
  intro x hx y hy e
  obtain ⟨C,_,z,hz,rfl⟩ := F.mem_basis.1 hx
  obtain ⟨D,_,t,ht,rfl⟩ := F.mem_basis.1 hy
  rw [inc.basisMap_value hx,inc.basisMap_value hy,inc.on_pair,inc.on_pair] at e
  obtain ⟨d,c⟩ := h.opair_inj e
  exact congrArg₂ h.opair d (h.opair_inj c).2

/-- Equation εᵦ ιᵦ = uᵦ of §2. -/
theorem augmentation_inclusion (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (T : ReverseGraphSystem h) {i : M} (oi : OrdinalIn r i) :
    h.compose ((inclusion T I oi).moduleMap N S) ((augmentation (stage T I oi)).moduleMap N S) =
      (augmentation (injections _ (T.graph i oi))).moduleMap N S := by
  let F := injections (h := h) _ (T.graph i oi)
  let G := stage T I oi
  let inc := inclusion T I oi
  let aug := augmentation G
  let u := augmentation F
  let k := TwoElementRing.coefficients N
  rw [Hom.moduleMap,Hom.moduleMap,FreeModule.map_comp k (inc.basisMap_function sub) (aug.basisMap_function sub)]
  apply congrArg (FreeModule.map k (F.basis S) ((terminal h).basis S))
  apply h.function_ext (h.compose_function (inc.basisMap_function sub) (aug.basisMap_function sub)) (u.basisMap_function sub)
  intro x hx
  rw [h.compose_value (inc.basisMap_function sub) hx,aug.basisMap_value (h.value_mem (inc.basisMap_function sub) hx),inc.basisMap_value hx,u.basisMap_value hx]
  obtain ⟨C,_,z,_,rfl⟩ := F.mem_basis.1 hx
  rw [inc.on_pair,aug.on_pair,u.on_pair]
  rfl

end
end Cotorsion.GBC.BoundedGraph.Presheaf
