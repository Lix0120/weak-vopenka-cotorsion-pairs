import WvpCpc.GBC.GraphPrecomposition
import WvpCpc.GBC.GlueGraphMaps

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H Y : M} (D : Charts (h:=h) H I S) (sub : SubsetOf r S (objects h I))
variable (gH : IsGraph r H) (gY : IsGraph r Y) (k : Coefficients h)
noncomputable section

def vectorSupport (z : M → M) (U : M) := support k (graphHoms h (D.rep U) Y) (z U)

theorem vectorSupport_class {z : M → M} (cz : h.ClassMap z) :
    h.ClassMap (D.vectorSupport (Y:=Y) k z) := support_class k (classMap_graphHoms h D.rep_class (h.classMap_const Y)) cz

structure StableSupport (z : M → M) (A : M) : Prop where
  bij : ∀ U, Tail (h:=h) H I A U → ∀ V, Tail (h:=h) H I A V → SubsetOf r U V →
    ∃ f, Injection h (D.vectorSupport (Y:=Y) k z V) (D.vectorSupport (Y:=Y) k z U) f ∧
      Surjection h (D.vectorSupport (Y:=Y) k z V) (D.vectorSupport (Y:=Y) k z U) f ∧
      ∀ x, r x (D.vectorSupport (Y:=Y) k z V) → h.value f x=h.compose (D.res U V) x

include sub gH gY in
theorem exists_stable_vectorSupport {z : M → M} (cz : h.ClassMap z) {p : M} (ip : Injection h (h.product k.naturals.set I) I p)
    (Z : D.CompatibleVectors (Y:=Y) k z) : ∃ A, r A (smallSubsets h H I) ∧ D.StableSupport (Y:=Y) k z A := by
  have empty : r h.emptySet (smallSubsets h H I) := (mem_smallSubsets h).2
    ⟨fun x hx => (h.not_mem_empty x hx).elim,h.identity h.emptySet,
      h.IsFunction_of_values (h.identity_function h.emptySet) (fun x hx => (h.not_mem_empty x hx).elim),fun x hx => (h.not_mem_empty x hx).elim⟩
  obtain ⟨A,ha,bij⟩ := exists_stable_support k ⟨_,empty⟩ (classMap_graphHoms h D.rep_class (h.classMap_const Y)) cz Z.1
    (SubsetOf r) (smallSubsets_countably_directed k.naturals ip) (fun U V x => h.compose (D.res U V) x)
    (fun U V => h.classMap_compose (h.classMap_const (D.res U V)) h.classMap_id) (fun U hu V hv uv j hj => by
      have ff := precompose_function h (D.rep_graph sub hu) gY (D.res_hom sub gH hu hv uv)
      obtain ⟨i,mi,ei⟩ := mem_support_map k ff ⟨z V,Z.1 V hv⟩ ((Z.2 U hu V hv uv).symm ▸ hj)
      exact ⟨i,mi,(precompose_value h ((mem_graphHoms h).1 ((mem_support k).1 mi).1)).symm.trans ei⟩)
  exact ⟨A,ha,⟨fun U hu V hv => bij U hu.1 hu.2 V hv.1 hv.2⟩⟩

include sub gH gY in
theorem StableSupport.global_section {z : M → M} (cz : h.ClassMap z) {A x : M} (ha : r A (smallSubsets h H I))
    (Q : TailCover (h:=h) H I A) (st : D.StableSupport (Y:=Y) k z A) (hx : r x (D.vectorSupport (Y:=Y) k z A)) :
    ∃ f, IsGraphHom r H Y f ∧ h.compose (D.inc A) f=x ∧
      ∀ U, Tail (h:=h) H I A U → r (h.compose (D.inc U) f) (D.vectorSupport (Y:=Y) k z U) := by
  let T := D.vectorSupport (Y:=Y) k z
  have aa : Tail (h:=h) H I A A := ⟨ha,fun _ m => m⟩
  let C := {p | r (h.second p) (T (h.first p)) ∧ h.compose (D.res A (h.first p)) (h.second p)=x}
  have cC : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_first.comp h (D.vectorSupport_class (Y:=Y) k cz)))
    ((h.classMap_compose (D.factor_class h.classMap_first (h.classMap_const (D.inc A))) h.classMap_second).equalizer h (h.classMap_const x))
  obtain ⟨w,cw,sel⟩ := h.choiceMap cC
  have rel (U i : M) : Rel r C U i ↔ r i (T U) ∧ h.compose (D.res A U) i=x := by simp [h.rel_iff,C]
  have lift (U : M) (hu : Tail (h:=h) H I A U) : r (w U) (T U) ∧ h.compose (D.res A U) (w U)=x := by
    obtain ⟨f,_,onto,ev⟩ := st.bij A aa U hu hu.2
    obtain ⟨y,hy,e⟩ := onto.onto x hx
    exact (rel U _).1 (sel U ⟨y,(rel U y).2 ⟨hy,(ev y hy).symm.trans e⟩⟩)
  have valid (U : M) (hu : Tail (h:=h) H I A U) : IsGraphHom r (D.rep U) Y (w U) :=
    (mem_graphHoms h).1 ((mem_support k).1 (lift U hu).1).1
  have compat (U : M) (hu : Tail (h:=h) H I A U) (V : M) (hv : Tail (h:=h) H I A V) (uv : SubsetOf r U V) :
      h.compose (D.res U V) (w V)=w U := by
    obtain ⟨f,j,_,ev⟩ := st.bij A aa U hu hu.2
    obtain ⟨g,t,_,et⟩ := st.bij U hu V hv uv
    have mw := (lift V hv).1
    have mm : r (h.compose (D.res U V) (w V)) (T U) := (et _ mw) ▸ h.value_mem t.func mw
    apply j.inj _ mm _ (lift U hu).1
    rw [ev _ mm,ev _ (lift U hu).1,← h.compose_assoc_values ((D.res_hom sub gH ha hu.1 hu.2).values (h:=h)).1
      ((D.res_hom sub gH hu.1 hv.1 uv).values (h:=h)).1 ((valid V hv).values (h:=h)).1]
    have chain := D.factor_chain ha hu.1 hv.1 hu.2 uv
    change h.compose (D.res A U) (D.res U V)=D.res A V at chain
    exact (congrArg (fun t => h.compose t (w V)) chain).trans ((lift V hv).2.trans (lift U hu).2.symm)
  obtain ⟨f,⟨gf,ef⟩,_⟩ := D.glue_maps Q gH gY cw valid compat
  exact ⟨f,gf,(ef A aa).trans ((compat A aa A aa (fun _ m => m)).symm.trans (lift A aa).2),
    fun U hu => (ef U hu).symm ▸ (lift U hu).1⟩

end
end Cotorsion.GBC.BoundedGraph.Charts
