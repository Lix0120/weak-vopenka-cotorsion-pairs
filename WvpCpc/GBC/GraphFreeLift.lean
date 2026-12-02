import WvpCpc.GBC.GraphFreeSections
import WvpCpc.GBC.PartialBasis

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H Y : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I))
variable (gH : IsGraph r H) (gY : IsGraph r Y) (k : Coefficients h)
noncomputable section

include sub gH gY in
theorem StableSupport.lift_support {z : M → M} (cz : h.ClassMap z) {A : M}
    (Q : TailCover (h:=h) H I A) (ha : r A (smallSubsets h H I)) (st : D.StableSupport (Y:=Y) k z A) :
    ∃ q : M → M, h.ClassMap q ∧ (∀ i, r i (D.vectorSupport (Y:=Y) k z A) → IsGraphHom r H Y (q i)) ∧
      ∀ U, Tail (h:=h) H I A U → ∀ f, r f (D.vectorSupport (Y:=Y) k z U) →
        r (h.compose (D.res A U) f) (D.vectorSupport (Y:=Y) k z A) ∧
        h.compose (D.inc U) (q (h.compose (D.res A U) f))=f := by
  let T := D.vectorSupport (Y:=Y) k z
  let stages := smallSubsets h H I
  let A' := h.classSection (h.subset_class h.classMap_first h.classMap_second) A stages
  have ma (U : M) : r U A' ↔ Tail (h:=h) H I A U := by simp [A',stages,Tail,h.mem_classSection]
  have C := (h.classMap_compose (h.classMap_second.comp h D.inc_class) h.classMap_first).membership h
    (h.classMap_second.comp h (D.vectorSupport_class (Y:=Y) k cz))
  let valid (f : M) := h.classSection C f stages
  have valid_class : h.ClassMap valid := h.classMap_classSection C h.classMap_id (h.classMap_const stages)
  have mv (f U : M) : r U (valid f) ↔ r U stages ∧ r (h.compose (D.inc U) f) (T U) := by
    simp [valid,C,T,h.mem_classSection]
  obtain ⟨F,mF⟩ := h.separation _ (h.subset_class (h.classMap_const A') valid_class) (graphHoms h H Y)
  have spec (f : M) : r f F ↔ IsGraphHom r H Y f ∧ ∀ U, Tail (h:=h) H I A U → r (h.compose (D.inc U) f) (T U) := by
    rw [mF,mem_graphHoms h (f:=f)]
    exact and_congr_right (fun _ => ⟨fun h U hu => ((mv f U).1 (h U ((ma U).2 hu))).2,
      fun h U hu => (mv f U).2 ⟨((ma U).1 hu).1,h U ((ma U).1 hu)⟩⟩)
  obtain ⟨q,cq,inv⟩ := ModelOps.partial_inverse h (h.classMap_compose (h.classMap_const (D.inc A)) h.classMap_id) F
  have qs (i : M) (mi : r i (T A)) : r (q i) F ∧ h.compose (D.inc A) (q i)=i := by
    obtain ⟨f,gf,ev,ok⟩ := st.global_section D sub gH gY k cz ha Q mi
    exact inv i ⟨f,(spec f).2 ⟨gf,ok⟩,ev⟩
  refine ⟨q,cq,fun i mi => ((spec _).1 (qs i mi).1).1,?_⟩
  intro U hu f mf
  obtain ⟨_,j,_,ev⟩ := st.bij A ⟨ha,fun _ m => m⟩ U hu hu.2
  have mi := (ev f mf) ▸ h.value_mem j.func mf
  let i := h.compose (D.res A U) f
  have ms := (spec _).1 (qs i mi).1
  have mu := ms.2 U hu
  refine ⟨mi,j.inj _ mu _ mf ?_⟩
  rw [ev _ mu,ev _ mf,← h.compose_assoc_values ((D.res_hom sub gH ha hu.1 hu.2).values (h:=h)).1
    ((mem_graphInjections h).1 (D.inc_inj sub gH hu.1)).2.func (ms.1.values (h:=h)).1,D.res_inc sub gH ha hu.1 hu.2]
  exact (qs i mi).2

include sub gH gY in
theorem restriction_comp {U V : M} (hu : small (h:=h) (H:=H) (I:=I) U) (hv : small (h:=h) (H:=H) (I:=I) V) (uv : SubsetOf r U V)
    (v : Vector k (graphHoms h H Y)) :
    h.value (precomposeCoefficients k (D.rep U) (D.rep V) Y (D.res U V)) (h.value (precomposeCoefficients k (D.rep V) H Y (D.inc V)) v.1)=
      h.value (precomposeCoefficients k (D.rep U) H Y (D.inc U)) v.1 := by
  have ginc {T : M} (mt : r T (smallSubsets h H I)) := ((mem_graphInjections h).1 (D.inc_inj sub gH mt)).1
  have b := precompose_function h (D.rep_graph sub hv) gY (ginc hv)
  have a := precompose_function h (D.rep_graph sub hu) gY (D.res_hom sub gH hu hv uv)
  have c := precompose_function h (D.rep_graph sub hu) gY (ginc hu)
  suffices e : (push k a).comp (push k b)=push k c from congrArg (fun F : Map k _ _ => (F v).1) e
  apply Coded.ext k ((coded_push k a).comp k (coded_push k b)) (coded_push k c)
  intro f
  have gf := (mem_graphHoms h).1 f.2
  let g : Point (r:=r) (graphHoms h (D.rep V) Y) := ⟨_,h.value_mem b f.2⟩
  change push k a (push k b (basisVector k f))=push k c (basisVector k f)
  rw [push_basis k b f,push_basis k a,push_basis k c]
  apply congrArg (basisVector k)
  apply Subtype.ext
  change h.value (precompose h (D.rep V) Y (D.res U V)) g.1=h.value (precompose h H Y (D.inc U)) f.1
  rw [precompose_value h ((mem_graphHoms h).1 g.2),precompose_value h gf]
  dsimp only [g]
  rw [precompose_value h gf,←h.compose_assoc_values ((D.res_hom sub gH hu hv uv).values (h:=h)).1
    ((ginc hv).values (h:=h)).1 (gf.values (h:=h)).1,D.res_inc sub gH hu hv uv]

include sub gH gY in
theorem exists_vector_of_restrictions {z : M → M} (cz : h.ClassMap z) {p : M} (ne : ∃ i, r i I)
    (ip : Injection h (h.product k.naturals.set I) I p) (Z : D.CompatibleVectors (Y:=Y) k z) :
    ∃ v, r v (coords k H Y) ∧ ∀ U, r U (smallSubsets h H I) → h.value (precomposeCoefficients k (D.rep U) H Y (D.inc U)) v=z U := by
  obtain ⟨A,ha,st⟩ := D.exists_stable_vectorSupport sub gH gY k cz ip Z
  obtain ⟨Q⟩ := tailCover k.naturals ip ne ha
  obtain ⟨q,cq,good,inv⟩ := st.lift_support D sub gH gY k cz Q ha
  obtain ⟨L,cL,eL⟩ := partial_basis k (I:=graphHoms h (D.rep A) Y) cq (fun i mi => (mem_graphHoms h).2 (good i mi))
  let s (U : M) (m : r U (smallSubsets h H I)) : Vector k (graphHoms h (D.rep U) Y) := ⟨z U,Z.1 U m⟩
  let v := L (s A ha)
  have tail (U : M) (hu : Tail (h:=h) H I A U) : h.value (precomposeCoefficients k (D.rep U) H Y (D.inc U)) v.1=z U := by
    have a := precompose_function h (D.rep_graph sub ha) gY (D.res_hom sub gH ha hu.1 hu.2)
    have b := precompose_function h (D.rep_graph sub hu.1) gY ((mem_graphInjections h).1 (D.inc_inj sub gH hu.1)).1
    have t : push k a (s U hu.1)=s A ha := Subtype.ext (Z.2 A ha U hu.1 hu.2)
    have eq := ((coded_push k b).comp k (cL.comp k (coded_push k a))).eq_on_support k (coded_id k _) (s U hu.1) (fun i mi => by
      have gf := (mem_graphHoms h).1 i.2
      have ei := precompose_value h (k:=D.res A U) gf
      obtain ⟨mr,er⟩ := inv U hu i.1 mi
      have ma : r (h.value (precompose h (D.rep U) Y (D.res A U)) i.1) (D.vectorSupport (Y:=Y) k z A) := ei ▸ mr
      change push k b (L (push k a (basisVector k i)))=basisVector k i
      rw [push_basis k a i,eL _ ma,push_basis k b]
      apply congrArg (basisVector k)
      apply Subtype.ext
      exact (precompose_value h (good _ ma)).trans ((congrArg (fun f => h.compose (D.inc U) (q f)) ei).trans er))
    change push k b (L (push k a (s U hu.1)))=s U hu.1 at eq
    rw [t] at eq
    exact congrArg Subtype.val eq
  refine ⟨v.1,v.2,fun U hu => ?_⟩
  let V := h.unionPair A U
  have hv := unionPair_small k.naturals ip ha hu
  have uv : SubsetOf r U V := fun _ m => h.mem_unionPair.2 (Or.inr m)
  have e := D.restriction_comp sub gH gY k hu hv uv v
  exact e.symm.trans ((congrArg (h.value _) (tail V ⟨hv,fun _ m => h.mem_unionPair.2 (Or.inl m)⟩)).trans (Z.2 U hu V hv uv))

end
end Cotorsion.GBC.BoundedGraph.Charts
