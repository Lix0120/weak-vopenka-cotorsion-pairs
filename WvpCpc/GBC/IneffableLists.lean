import WvpCpc.GBC.GenericTheorem

namespace Cotorsion.GBC.Ineffable
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

private theorem entries_class : {p | ∀ i, r i (h.first p) → SubsetOf r (h.value (h.second p) i) i} ∈ classes := by
  apply h.all_mem_class h.classMap_first
  let f := h.classMap_first.comp h h.classMap_second
  simpa only [Function.comp_apply,h.mem_powerSet] using
    (f.apply h h.classMap_second).membership h (h.classMap_second.comp h power_class)

def lists (A : M) := h.classSection (entries_class h) A (h.functions A (h.powerSet A))

theorem mem_lists {A l : M} : r l (lists h A) ↔
    IsFunction r A (h.powerSet A) l ∧ ∀ i, r i A → SubsetOf r (h.value l i) i := by
  simp only [lists,h.mem_classSection,h.mem_functions,Set.mem_setOf_eq,h.first_pair,h.second_pair]

theorem lists_class {A : M → M} (cA : h.ClassMap A) : h.ClassMap (fun p => lists h (A p)) :=
  h.classMap_classSection (entries_class h) cA (ModelOps.classMap_functions h cA (cA.comp h power_class))

private theorem agreement_class' :
    {p | h.value (h.first (h.first p)) (h.second p) = h.interSet (h.second (h.first p)) (h.second p)} ∈ classes :=
  ((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second).equalizer h
    (h.classMap_interSet (h.classMap_first.comp h h.classMap_second) h.classMap_second)

/-- The operation e of Corollary 3.2. -/
def agreement (A l B : M) := h.classSection (agreement_class' h) (h.opair l B) A

theorem mem_agreement {A l B i : M} : r i (agreement h A l B) ↔ r i A ∧ h.value l i=h.interSet B i := by
  simp only [agreement,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

theorem agreement_class {A l B : M → M} (cA : h.ClassMap A) (cl : h.ClassMap l) (cB : h.ClassMap B) :
    h.ClassMap (fun p => agreement h (A p) (l p) (B p)) := h.classMap_classSection _ (cl.pair h cB) cA

def listOf {U : M → M} (cU : h.ClassMap U) (A : M) := h.table _ (h.classMap_interSet (h.classMap_second.comp h cU) h.classMap_second) h.emptySet A

theorem listOf_value {U : M → M} (cU : h.ClassMap U) {A i : M} (mi : r i A) :
    h.value (listOf h cU A) i=h.interSet (U i) i := by simp only [listOf,h.table_val _ _ _ _ mi,Function.comp_apply,h.second_pair]

theorem listOf_class {U A : M → M} (cU : h.ClassMap U) (cA : h.ClassMap A) : h.ClassMap (fun p => listOf h cU (A p)) :=
  Model.ClassMap.table_params h _ (h.classMap_const _) cA

theorem listOf_mem {U : M → M} (cU : h.ClassMap U) {A : M} (tr : ∀ i, r i A → SubsetOf r i A) : r (listOf h cU A) (lists h A) := by
  obtain ⟨_,ff,_⟩ := h.table_function (h.classMap_interSet (h.classMap_second.comp h cU) h.classMap_second) h.emptySet A
  have atI (i : M) (mi : r i A) : SubsetOf r (h.value (listOf h cU A) i) i := by
    rw [listOf_value h cU mi]
    exact fun _ my => (h.mem_interSet.1 my).2
  exact (mem_lists h).2 ⟨h.IsFunction_of_values ff (fun i mi => (h.mem_powerSet _ _).2 (fun x mx => tr i mi x (atI i mi _ mx))),atI⟩

def emptyList (A : M) := listOf h (h.classMap_const h.emptySet) A

theorem emptyList_value {A i : M} (mi : r i A) : h.value (emptyList h A) i=h.emptySet :=
  (listOf_value h _ mi).trans (h.extensional _ _ (fun x => ⟨fun m => (h.mem_interSet.1 m).1,fun m => (h.not_mem_empty x m).elim⟩))

theorem restrict_list {A B l : M} (sub : SubsetOf r A B) (tr : ∀ i, r i A → SubsetOf r i A) (ml : r l (lists h B)) :
    r (h.restrict l A) (lists h A) := by
  have entries := ((mem_lists h).1 ml).2
  refine (mem_lists h).2 ⟨h.restrict_function (fun i mi => (h.mem_powerSet _ _).2 (fun x mx => tr _ mi x (entries i (sub _ mi) _ mx))),?_⟩
  intro i mi
  rw [h.restrict_value _ mi]
  exact entries i (sub _ mi)

theorem restrict_listOf {U : M → M} (cU : h.ClassMap U) {A B : M} (oa : OrdinalIn r A) (ob : OrdinalIn r B) (sub : SubsetOf r A B) :
    h.restrict (listOf h cU B) A=listOf h cU A := by
  apply h.function_ext ((mem_lists h).1 (restrict_list h sub oa.1 (listOf_mem h cU ob.1))).1 ((mem_lists h).1 (listOf_mem h cU oa.1)).1
  intro i mi
  rw [h.restrict_value _ mi,listOf_value h cU (sub _ mi),listOf_value h cU mi]

theorem restrict_agreement {A B l X : M} (oa : OrdinalIn r A) (sub : SubsetOf r A B) :
    h.interSet (agreement h B l X) A=agreement h A (h.restrict l A) (h.interSet X A) := by
  apply h.extensional
  intro i
  simp only [h.mem_interSet,mem_agreement h]
  by_cases mi : r i A
  · have cut : h.interSet (h.interSet X A) i=h.interSet X i := h.extensional _ _ (fun y => by
      simp only [h.mem_interSet]
      exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,oa.1 _ mi _ m.2⟩,m.2⟩⟩)
    simp only [mi,sub i mi,h.restrict_value _ mi,cut,true_and,and_true]
  · simp only [mi,and_false,false_and]

end
end Cotorsion.GBC.Ineffable
