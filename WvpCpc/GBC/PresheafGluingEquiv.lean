import WvpCpc.GBC.PresheafGluing

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson ReverseGraphSystem
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} (D : Charts (h:=h) H I S) (T : ReverseGraphSystem h)
noncomputable section

def tailSet (H I A : M) := (h.separation _ (h.subset_class (h.classMap_const A) h.classMap_id) (smallSubsets h H I)).choose

theorem mem_tailSet {A U : M} : r U (tailSet (h:=h) H I A) ↔ Tail (h:=h) H I A U :=
  (h.separation _ (h.subset_class (h.classMap_const A) h.classMap_id) (smallSubsets h H I)).choose_spec U

def sectionBound (X i : M) := h.unionSet (h.classImage (T.presheaf_class X (h.classMap_const i) D.rep_class) (smallSubsets h H I))

theorem mem_sectionBound {X i U z : M} (hu : r U (smallSubsets h H I)) (mz : r z (T.presheaf X i (D.rep U))) :
    r z (D.sectionBound T X i) :=
  (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage _ _ _).2 ⟨U,hu,rfl⟩,mz⟩

structure SectionCode (X i A w : M) : Prop where
  func : IsFunction r (tailSet (h:=h) H I A) (D.sectionBound T X i) w
  section_mem : D.PresheafSection T X i A (h.value w)

def restrictionCode (A z : M) :=
  h.table (fun p => restrictElement h (D.inc (h.second p)) (h.first p))
    (restrictElement_class h (h.classMap_second.comp h D.inc_class) h.classMap_first) z (tailSet (h:=h) H I A)

theorem restrictionCode_class (A : M) : h.ClassMap (D.restrictionCode A) :=
  (restrictElement_class h (h.classMap_second.comp h D.inc_class) h.classMap_first).table_params h h.classMap_id (h.classMap_const _)

theorem restrictionCode_value (A z U : M) (hu : Tail (h:=h) H I A U) :
    h.value (D.restrictionCode A z) U=restrictElement h (D.inc U) z := by
  simp only [restrictionCode,h.table_val _ _ _ _ (mem_tailSet.2 hu),h.second_pair,h.first_pair]

theorem restrictionCode_section (sub : SubsetOf r S (objects h I)) {X i A z : M} (gH : IsGraph r H)
    (oi : OrdinalIn r i) (mz : r z (T.presheaf X i H)) : D.SectionCode T X i A (D.restrictionCode A z) := by
  have Z := D.presheaf_to_section (A:=A) sub gH T oi mz
  have ft := (h.table_function (restrictElement_class h (h.classMap_second.comp h D.inc_class) h.classMap_first) z (tailSet (h:=h) H I A)).choose_spec.1
  refine ⟨h.IsFunction_of_values ft (fun U m => (D.restrictionCode_value _ _ _ (mem_tailSet.1 m)).symm ▸ D.mem_sectionBound T (mem_tailSet.1 m).1 (Z.mem _ (mem_tailSet.1 m))),?_⟩
  exact ⟨fun U hu => (D.restrictionCode_value _ _ _ hu).symm ▸ Z.mem _ hu,fun U hu V hv uv => by
    rw [D.restrictionCode_value _ _ _ hu,D.restrictionCode_value _ _ _ hv];exact Z.restrict _ hu _ hv uv⟩

/-- The set in the model of all compatible families on the tail, and its bijection from Fᵢ(H). -/
theorem presheaf_bijection (sub : SubsetOf r S (objects h I)) (N : NaturalNumbers h) {A p : M}
    (ip : Injection h (h.product N.set I) I p) (hi : ∃ x, r x I) (ha : r A (smallSubsets h H I)) (gH : IsGraph r H)
    {X i : M} (oi : OrdinalIn r i) :
    ∃ Z e, (∀ w, r w Z ↔ D.SectionCode T X i A w) ∧ Injection h (T.presheaf X i H) Z e ∧ Surjection h (T.presheaf X i H) Z e ∧
      ∀ z, r z (T.presheaf X i H) → ∀ U, Tail (h:=h) H I A U → h.value (h.value e z) U = restrictElement h (D.inc U) z := by
  obtain ⟨Z,e,ff,ev,sur⟩ := (D.restrictionCode_class A).onSet h (T.presheaf X i H)
  have covered (w : M) (sw : D.SectionCode T X i A w) : ∃ z, r z (T.presheaf X i H) ∧ D.restrictionCode A z=w := by
    obtain ⟨z,⟨mz,rz⟩,_⟩ := D.glue_presheaf_code N ip hi ha gH T oi sw.section_mem
    exact ⟨z,mz,h.function_ext (D.restrictionCode_section T sub gH oi mz).func sw.func
      (fun U m => (D.restrictionCode_value A z U (mem_tailSet.1 m)).trans (rz U (mem_tailSet.1 m)))⟩
  refine ⟨Z,e,fun w => ?_,⟨ff,?_⟩,⟨ff,?_⟩,fun z mz U hu => (congrArg (fun t => h.value t U) (ev z mz)).trans (D.restrictionCode_value A z U hu)⟩
  · constructor
    · intro mw
      obtain ⟨z,mz,rfl⟩ := (sur w).1 mw
      exact D.restrictionCode_section T sub gH oi mz
    · intro sw
      obtain ⟨z,mz,ew⟩ := covered w sw
      exact (sur w).2 ⟨z,mz,ew.symm⟩
  · intro a ma b mb eqn
    have eq := (ev a ma).symm.trans (eqn.trans (ev b mb))
    have sw := (D.restrictionCode_section T sub (A:=A) gH oi mb).section_mem
    apply (D.glue_presheaf_code N ip hi ha gH T oi sw).unique
    · exact ⟨ma,fun U hu => (D.restrictionCode_value A a U hu).symm.trans (congrArg (fun t => h.value t U) eq)⟩
    · exact ⟨mb,fun U hu => (D.restrictionCode_value A b U hu).symm⟩
  · intro w mw
    obtain ⟨z,mz,ew⟩ := (sur w).1 mw
    exact ⟨z,mz,(ev _ mz).trans ew.symm⟩

end
end Cotorsion.GBC.BoundedGraph.Charts
