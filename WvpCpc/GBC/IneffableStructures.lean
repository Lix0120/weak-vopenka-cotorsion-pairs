import WvpCpc.GBC.IneffableLanguage

namespace Cotorsion.GBC.Ineffable.Data
open Wilson InverseSystem.Material RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (d : Data h)
noncomputable section
open scoped Classical

/-- The predicates for the two sorts, the constants, and the graphs of the operations. -/
def satisfies (A : M) (v : Fin 3 → M) : Fin 9 → Prop :=
  ![h.first (v 0)=h.natOrdinal 0,
    h.first (v 0)=h.natOrdinal 1,
    v 0=setTag h h.emptySet,
    v 0=setTag h (d.markedSet A),
    v 0=listTag h (listOf h d.entry_class A),
    v 0=listTag h (emptyList h A),
    h.first (v 0)=h.natOrdinal 0 ∧ v 1=setTag h (h.diffSet A (h.second (v 0))),
    h.first (v 0)=h.natOrdinal 0 ∧ h.first (v 1)=h.natOrdinal 0 ∧
      v 2=setTag h (h.interSet (h.second (v 0)) (h.second (v 1))),
    h.first (v 0)=h.natOrdinal 1 ∧ h.first (v 1)=h.natOrdinal 0 ∧
      v 2=setTag h (agreement h A (h.second (v 0)) (h.second (v 1)))]

theorem satisfies_class {A : M → M} (cA : h.ClassMap A) {v : Fin 3 → M → M}
    (cv : ∀ i, h.ClassMap (v i)) (i : Fin 9) : {p | d.satisfies (A p) (fun j => v j p) i} ∈ classes := by
  let kind (j : Fin 3) (n : ℕ) := ((cv j).comp h h.classMap_first).equalizer h (h.classMap_const (h.natOrdinal n))
  let arg (j : Fin 3) := (cv j).comp h h.classMap_second
  fin_cases i
  · exact kind 0 0
  · exact kind 0 1
  · exact (cv 0).equalizer h (h.classMap_const _)
  · exact (cv 0).equalizer h ((d.markedSet_class cA).comp h (setTag_class h))
  · exact (cv 0).equalizer h ((listOf_class h d.entry_class cA).comp h (listTag_class h))
  · exact (cv 0).equalizer h ((listOf_class h (h.classMap_const h.emptySet) cA).comp h (listTag_class h))
  · exact h.class_conj (kind 0 0) ((cv 1).equalizer h ((h.classMap_diffSet cA (arg 0)).comp h (setTag_class h)))
  · exact h.class_conj (kind 0 0) (h.class_conj (kind 1 0)
      ((cv 2).equalizer h ((h.classMap_interSet (arg 0) (arg 1)).comp h (setTag_class h))))
  · exact h.class_conj (kind 0 1) (h.class_conj (kind 1 0)
      ((cv 2).equalizer h ((agreement_class h cA (arg 0) (arg 1)).comp h (setTag_class h))))

def coordinates (t : M) (i : Fin 3) := h.value t (h.natOrdinal i.val)

def row (A : M) (i : Fin 9) := h.classSection
  (d.satisfies_class h.classMap_first (fun j => h.classMap_second.apply h (h.classMap_const (h.natOrdinal j.val))) i)
  A (h.functions (h.natOrdinal (arities i)) (vertices h A))

theorem mem_row {A t : M} {i : Fin 9} : r t (d.row A i) ↔
    IsFunction r (h.natOrdinal (arities i)) (vertices h A) t ∧ d.satisfies A (coordinates (h:=h) t) i := by
  simp only [row,h.mem_classSection,h.mem_functions,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  rfl

theorem row_class {A : M → M} (cA : h.ClassMap A) (i : Fin 9) : h.ClassMap (fun p => d.row (A p) i) :=
  h.classMap_classSection _ cA (ModelOps.classMap_functions h (h.classMap_const _) (vertices_class h cA))

def namedAtom (A ξ : M) := setTag h (h.interSet (h.upair ξ ξ) A)

theorem namedAtom_class {A ξ : M → M} (cA : h.ClassMap A) (cξ : h.ClassMap ξ) :
    h.ClassMap (fun p => namedAtom (h:=h) (A p) (ξ p)) :=
  (h.classMap_interSet (NaturalNumbers.singleton_class cξ) cA).comp h (setTag_class h)

def atomRow (A ξ : M) := h.classSection
  ((h.classMap_second.apply h (h.classMap_const (h.natOrdinal 0))).equalizer h
    (namedAtom_class (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second)))
  (h.opair A ξ) (h.functions (h.natOrdinal 1) (vertices h A))

theorem mem_atomRow {A ξ t : M} : r t (atomRow (h:=h) A ξ) ↔
    IsFunction r (h.natOrdinal 1) (vertices h A) t ∧ h.value t (h.natOrdinal 0)=namedAtom (h:=h) A ξ := by
  simp only [atomRow,h.mem_classSection,h.mem_functions,Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair]

theorem atomRow_class {A ξ : M → M} (cA : h.ClassMap A) (cξ : h.ClassMap ξ) :
    h.ClassMap (fun p => atomRow (h:=h) (A p) (ξ p)) :=
  h.classMap_classSection _ (cA.pair h cξ) (ModelOps.classMap_functions h (h.classMap_const _) (vertices_class h cA))

def rowAt (A s : M) := if h.first s=h.natOrdinal 0 then h.value (h.finFunction (d.row A)) (h.second s)
  else atomRow (h:=h) A (h.second s)

theorem rowAt_class {A s : M → M} (cA : h.ClassMap A) (cs : h.ClassMap s) : h.ClassMap (fun p => d.rowAt (A p) (s p)) :=
  Model.ClassMap.ite h ((cs.comp h h.classMap_first).equalizer h (h.classMap_const _))
    ((h.finFunction_class (d.row_class cA)).apply h (cs.comp h h.classMap_second)) (atomRow_class cA (cs.comp h h.classMap_second))

variable (N : NaturalNumbers h)

theorem row_mem_words (A : M) (i : Fin 9) : r (d.row A i) (h.powerSet (N.words (vertices h A))) :=
  (h.mem_powerSet _ _).2 (fun _ mt => N.mem_words.2 ⟨_,numeral_mem h N _,(d.mem_row.1 mt).1⟩)

include N in
theorem rowAt_symbol (A : M) (i : Fin 9) : d.rowAt A (symbol h i)=d.row A i := by
  simp only [rowAt,symbol,setTag,h.first_pair,h.second_pair,ite_true]
  exact h.finFunction_value (d.row_mem_words N A) i

theorem rowAt_atom (A ξ : M) : d.rowAt A (atom h ξ)=atomRow (h:=h) A ξ := by
  simp only [rowAt,atom,listTag,h.first_pair,h.second_pair,if_neg (tag_ne h).symm]

def stage (θ A : M) := h.opair (vertices h A) (h.table _ (d.rowAt_class h.classMap_first h.classMap_second) A (symbols h θ))

@[simp] theorem stage_carrier (θ A : M) : h.first (d.stage θ A)=vertices h A := h.first_pair ..

theorem stage_class (θ : M) {A : M → M} (cA : h.ClassMap A) : h.ClassMap (fun p => d.stage θ (A p)) :=
  (vertices_class h cA).pair h (Model.ClassMap.table_params h _ cA (h.classMap_const _))

theorem stage_relation {θ A s : M} (ms : r s (symbols h θ)) :
    relation (h:=h) (d.stage θ A) s=d.rowAt A s := by
  simp only [stage,relation,h.second_pair,h.table_val _ _ _ _ ms,h.first_pair]

theorem symbol_mem (θ : M) (i : Fin 9) : r (symbol h i) (symbols h θ) := (mem_symbols h).2 (Or.inl ⟨i,rfl⟩)
theorem atom_mem {θ ξ : M} (mξ : r ξ (h.successor θ)) : r (atom h ξ) (symbols h θ) :=
  (mem_symbols h).2 (Or.inr ⟨ξ,mξ,rfl⟩)

include N in
theorem stage_symbol (θ A : M) (i : Fin 9) : relation (h:=h) (d.stage θ A) (symbol h i)=d.row A i :=
  (d.stage_relation (symbol_mem θ i)).trans (d.rowAt_symbol N A i)
theorem stage_atom {θ ξ : M} (A : M) (mξ : r ξ (h.successor θ)) :
    relation (h:=h) (d.stage θ A) (atom h ξ)=atomRow (h:=h) A ξ :=
  (d.stage_relation (atom_mem mξ)).trans (d.rowAt_atom A ξ)

theorem stage_structure (θ A : M) : (language h N θ).Structure (d.stage θ A) := by
  refine ⟨by simp only [stage,h.first_pair,h.second_pair],?_,?_⟩
  · simp only [stage,h.first_pair,h.second_pair]
    obtain ⟨_,ff,_⟩ := h.table_function (d.rowAt_class h.classMap_first h.classMap_second) A (symbols h θ)
    apply h.IsFunction_of_values ff
    intro s ms
    rw [h.table_val _ _ _ _ ms,h.first_pair,h.second_pair]
    rcases (mem_symbols h).1 ms with ⟨i,rfl⟩ | ⟨ξ,mξ,rfl⟩
    · rw [d.rowAt_symbol N]
      exact d.row_mem_words N A i
    · rw [d.rowAt_atom]
      exact (h.mem_powerSet _ _).2 (fun t mt => N.mem_words.2 ⟨_,numeral_mem h N 1,(mem_atomRow.1 mt).1⟩)
  · intro s ms t mt
    change r s (symbols h θ) at ms
    change IsFunction r (h.value (arityTable h θ) s) _ t
    rw [arityTable_value h ms,d.stage_carrier]
    rcases (mem_symbols h).1 ms with ⟨i,rfl⟩ | ⟨ξ,mξ,rfl⟩
    · rw [d.stage_symbol N] at mt
      rw [arityAt_symbol h N]
      exact (d.mem_row.1 mt).1
    · rw [d.stage_atom A mξ] at mt
      rw [arityAt_atom]
      exact (mem_atomRow.1 mt).1

end
end Cotorsion.GBC.Ineffable.Data
