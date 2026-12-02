import WvpCpc.GBC.RelationGraphHom

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem power_class : h.ClassMap h.powerSet := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .all 2 (.iff (.mem (v 2) (v 0)) (.allIn 3 (v 2) (.mem (v 3) (v 1))))
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula p Fin.elim0 (fun i => Fin.elim0 i) σ Fin.elim0
  intro x y
  simp [p,σ,v,SetFormula.interpret,SetFormula.allIn,SetTerm.interpret,Function.update]
  exact ⟨fun e => h.extensional _ _ (fun z => (e z).trans (h.mem_powerSet _ _).symm),fun e => e ▸ fun _ => h.mem_powerSet _ _⟩

theorem Word.wf_class {a : M → M} (ca : h.ClassMap a) : {x | WF h (a x)} ∈ classes := by
  let w := Expr.var (A := ℕ)
  let proper : SetFormula 1 := .ex 4 (.ex 5 (.conj (.pred 0 (.pair (w 2) (w 4))) (.conj (.pred 0 (.pair (w 3) (w 5)))
    (.conj (.mem (w 4) (w 5)) (.allIn 6 (w 4) (.eq (.app (w 2) (w 6)) (.app (w 3) (w 6))))))))
  let p : SetFormula 1 := .all 1 (.imp (.allIn 2 (w 1) (.mem (w 2) (w 0)))
    (.imp (.exIn 2 (w 1) (.eq (w 2) (w 2))) (.exIn 2 (w 1) (.allIn 3 (w 1) (.imp proper .falsum)))))
  have g (x y : M) : h.opair x y ∈ h.classGraph h.domain ↔ y = h.domain x := (h.rel_iff _).symm.trans h.rel_classGraph
  have L := h.formula_class p (K := fun _ => h.classGraph h.domain) (fun _ => h.classMap_domain)
    (n := 0) (fun _ => a) (fun _ => ca)
  convert L using 1
  ext x
  simp [p,proper,w,SetFormula.interpret,SetFormula.allIn,SetFormula.exIn,SetTerm.interpret,Function.update,
    g,Word.WF,Word.ProperPrefix,Word.Prefix,SubsetOf]

namespace PowerPresentation
variable (N : NaturalNumbers h)

/-- The sorts for the natural numbers, the coordinate maps, and the subsets of words. -/
def sorts (X : M) : Fin 3 → M := ![N.set,N.words N.set,h.powerSet (N.words X)]

def signature : Fin 11 → Fin 4 → Fin 3 :=
  ![![0,0,0,0], ![0,0,0,0], ![1,0,0,0], ![1,0,0,0],
    ![2,2,2,0], ![2,2,0,0], ![0,2,0,0], ![0,1,2,2], ![0,2,2,0], ![2,0,0,0], ![2,0,0,0]]

/-- The relations for zero, successor, domain, evaluation, and the pointed power structure. -/
def test (X C : M) (t : Fin 4 → M) : Fin 11 → Prop :=
  ![t 0 = h.emptySet,
    t 1 = h.successor (t 0),
    t 1 = h.domain (t 0),
    r (t 1) (h.domain (t 0)) ∧ t 2 = h.value (t 0) (t 1),
    t 2 = h.interSet (t 0) (t 1),
    t 1 = h.diffSet (N.words X) (t 0),
    t 1 = h.functions (t 0) X,
    (IsFunction r (h.domain (t 1)) (t 0) (t 1) ∧ SubsetOf r (t 2) (h.functions (h.domain (t 1)) X)) ∧
      t 3 = Word.pull h X (t 0) (t 1) (t 2),
    SubsetOf r (t 1) (h.functions (h.successor (t 0)) X) ∧ t 2 = Word.bounded h X (t 0) (t 1),
    Word.WF h (t 0),
    t 0 = N.words C]

private theorem sub_class {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) : {x | SubsetOf r (a x) (b x)} ∈ classes := by
  simpa only [Function.comp_apply,h.mem_powerSet] using ca.membership h (cb.comp h power_class)

private theorem func_class {a b q : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) (cq : h.ClassMap q) :
    {x | IsFunction r (a x) (b x) (q x)} ∈ classes := by
  simpa only [h.mem_functions] using cq.membership h (ModelOps.classMap_functions h ca cb)

theorem test_class {X C : M → M} (cX : h.ClassMap X) (cC : h.ClassMap C) {t : Fin 4 → M → M}
    (ct : ∀ j, h.ClassMap (t j)) (i : Fin 11) : {z | test N (X z) (C z) (fun j => t j z) i} ∈ classes := by
  fin_cases i
  · exact (ct 0).equalizer h (h.classMap_const h.emptySet)
  · exact (ct 1).equalizer h ((ct 0).comp h h.classMap_successor)
  · exact (ct 1).equalizer h ((ct 0).comp h h.classMap_domain)
  · exact h.class_conj ((ct 1).membership h ((ct 0).comp h h.classMap_domain)) ((ct 2).equalizer h (Model.ClassMap.apply h (ct 0) (ct 1)))
  · exact (ct 2).equalizer h (h.classMap_interSet (ct 0) (ct 1))
  · exact (ct 1).equalizer h (h.classMap_diffSet (cX.comp h N.words_class) (ct 0))
  · exact (ct 1).equalizer h (ModelOps.classMap_functions h (ct 0) cX)
  · exact h.class_conj (h.class_conj (func_class ((ct 1).comp h h.classMap_domain) (ct 0) (ct 1))
      (sub_class (ct 2) (ModelOps.classMap_functions h ((ct 1).comp h h.classMap_domain) cX)))
      ((ct 3).equalizer h (Word.pull_class h cX (ct 0) (ct 1) (ct 2)))
  · exact h.class_conj (sub_class (ct 1) (ModelOps.classMap_functions h ((ct 0).comp h h.classMap_successor) cX))
      ((ct 2).equalizer h (Word.bounded_class h cX (ct 0) (ct 1)))
  · exact Word.wf_class (ct 0)
  · exact (ct 0).equalizer h (cC.comp h N.words_class)

private def admissible (i : Fin 11) : Set M :=
  {z | test N (h.first (h.first z)) (h.second (h.first z)) (fun j => h.tupleEntry j (h.second z)) i}
private theorem admissible_class (i : Fin 11) : admissible N i ∈ classes :=
  test_class N (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second)
    (fun j => h.classMap_second.comp h (h.classMap_tupleEntry j)) i

def structureOn (X C : M) : RelStructure h signature where
  carrier := sorts N X
  relation i := h.classSection (admissible_class N i) (h.opair X C) (h.tupleSet (fun j => sorts N X (signature i j)))
  typed _ _ m := ((h.mem_classSection _).1 m).1

theorem tuple_mem {X C : M} (i : Fin 11) (t : Fin 4 → M) :
    r (h.tupleCode t) ((structureOn N X C).relation i) ↔
    (∀ j, r (t j) (sorts N X (signature i j))) ∧ test N X C t i := by
  simp only [structureOn,h.mem_classSection,h.mem_tupleSet,admissible,Set.mem_setOf_eq,h.first_pair,h.second_pair,h.tupleEntry_code]
  constructor
  · rintro ⟨⟨v,hv,e⟩,q⟩
    have eq : t = v := funext (fun j => by simpa only [h.tupleEntry_code] using congrArg (h.tupleEntry j) e)
    exact ⟨eq ▸ hv,q⟩
  · exact fun ⟨ht,q⟩ => ⟨⟨t,ht,rfl⟩,q⟩

theorem sorts_class {X : M → M} (cX : h.ClassMap X) (i : Fin 3) : h.ClassMap (fun z => sorts N (X z) i) := by
  fin_cases i
  · exact h.classMap_const _
  · exact h.classMap_const _
  · exact (cX.comp h N.words_class).comp h power_class

theorem relations_class {X C : M → M} (cX : h.ClassMap X) (cC : h.ClassMap C) (i : Fin 11) :
    h.ClassMap (fun z => ((structureOn N (X z) (C z)).relation i)) :=
  h.classMap_classSection (admissible_class N i) (cX.pair h cC) (h.classMap_tupleSet (fun j => sorts_class N cX (signature i j)))

end PowerPresentation
end
end Cotorsion.GBC.Wilson
