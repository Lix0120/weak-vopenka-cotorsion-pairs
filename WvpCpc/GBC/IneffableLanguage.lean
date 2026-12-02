import WvpCpc.GBC.FiniteArguments
import WvpCpc.GBC.IneffableLists

namespace Cotorsion.GBC.Ineffable
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable (h)

def setTag (x : M) := h.opair (h.natOrdinal 0) x
def listTag (x : M) := h.opair (h.natOrdinal 1) x
theorem setTag_class : h.ClassMap (setTag h) := (h.classMap_const _).pair h h.classMap_id
theorem listTag_class : h.ClassMap (listTag h) := (h.classMap_const _).pair h h.classMap_id
theorem tag_ne : h.natOrdinal 0 ≠ h.natOrdinal 1 := fun e => Nat.zero_ne_one (h.natOrdinal_injective e)
theorem disjoint_tags (x y : M) : setTag h x ≠ listTag h y := fun e => tag_ne h (h.opair_inj e).1

def vertices (A : M) := h.unionPair (h.classImage (setTag_class h) (h.powerSet A)) (h.classImage (listTag_class h) (lists h A))
theorem vertices_class {A : M → M} (cA : h.ClassMap A) : h.ClassMap (fun p => vertices h (A p)) :=
  h.classMap_unionPair (h.classMap_classImage (setTag_class h) (cA.comp h power_class)) (h.classMap_classImage (listTag_class h) (lists_class h cA))
theorem mem_vertices {A x : M} : r x (vertices h A) ↔
    (∃ s, SubsetOf r s A ∧ setTag h s=x) ∨ ∃ l, r l (lists h A) ∧ listTag h l=x := by
  simp only [vertices,h.mem_unionPair,h.mem_classImage,h.mem_powerSet]
theorem setTag_mem {A x : M} : r (setTag h x) (vertices h A) ↔ SubsetOf r x A := by
  rw [mem_vertices h]
  exact ⟨fun m => m.elim (fun ⟨_,ms,e⟩ => (h.opair_inj e).2 ▸ ms) (fun ⟨_,_,e⟩ => (disjoint_tags h _ _ e.symm).elim),
    fun m => Or.inl ⟨x,m,rfl⟩⟩
theorem listTag_mem {A x : M} : r (listTag h x) (vertices h A) ↔ r x (lists h A) := by
  rw [mem_vertices h]
  exact ⟨fun m => m.elim (fun ⟨_,_,e⟩ => (disjoint_tags h _ _ e).elim) (fun ⟨_,ms,e⟩ => (h.opair_inj e).2 ▸ ms),
    fun m => Or.inr ⟨x,m,rfl⟩⟩

def symbol (i : Fin 9) := setTag h (h.natOrdinal i.val)
abbrev atom := listTag h
def symbols (θ : M) := h.unionPair (h.classImage (setTag_class h) (h.natOrdinal 9)) (h.classImage (listTag_class h) (h.successor θ))
theorem mem_symbols {θ s : M} : r s (symbols h θ) ↔ (∃ i, symbol h i=s) ∨ ∃ ξ, r ξ (h.successor θ) ∧ atom h ξ=s := by
  simp only [symbols,h.mem_unionPair,h.mem_classImage,h.mem_natOrdinal_iff]
  apply or_congr_left
  exact ⟨fun ⟨_,⟨i,rfl⟩,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨_,⟨i,rfl⟩,e⟩⟩

def arities : Fin 9 → ℕ := ![1,1,1,1,1,1,2,3,3]
def arityAt (s : M) := if h.first s=h.natOrdinal 0 then h.value (h.finFunction (fun i => h.natOrdinal (arities i))) (h.second s) else h.natOrdinal 1
theorem arityAt_class : h.ClassMap (arityAt h) := Model.ClassMap.ite h
  (h.classMap_first.equalizer h (h.classMap_const _)) ((h.classMap_const _).apply h h.classMap_second) (h.classMap_const _)
theorem numeral_mem (N : NaturalNumbers h) (n : ℕ) : r (h.natOrdinal n) N.set := by
  induction n with
  | zero => exact N.zero
  | succ n ih => exact N.succ ih
theorem arityAt_symbol (N : NaturalNumbers h) (i : Fin 9) : arityAt h (symbol h i)=h.natOrdinal (arities i) := by
  simp only [arityAt,symbol,setTag,h.first_pair,h.second_pair,ite_true]
  exact h.finFunction_value (fun j => numeral_mem h N (arities j)) i
theorem arityAt_atom (ξ : M) : arityAt h (atom h ξ)=h.natOrdinal 1 := by
  simp only [arityAt,atom,listTag,h.first_pair,if_neg (tag_ne h).symm]

def arityTable (θ : M) := h.table _ (h.classMap_second.comp h (arityAt_class h)) h.emptySet (symbols h θ)
theorem arityTable_value {θ s : M} (ms : r s (symbols h θ)) : h.value (arityTable h θ) s=arityAt h s := by
  simp only [arityTable,h.table_val _ _ _ _ ms,Function.comp_apply,h.second_pair]

/-- The unary predicates for the two sorts and the constants, and the graphs of complement, intersection and e. -/
def language (N : NaturalNumbers h) (θ : M) : RelationalLanguage N where
  symbols := symbols h θ
  arity := arityTable h θ
  function := by
    obtain ⟨_,ff,_⟩ := h.table_function (h.classMap_second.comp h (arityAt_class h)) h.emptySet (symbols h θ)
    apply h.IsFunction_of_values ff
    intro s ms
    rw [←arityTable,arityTable_value h ms]
    rcases (mem_symbols h).1 ms with ⟨i,rfl⟩ | ⟨ξ,_,rfl⟩
    · rw [arityAt_symbol h N]
      exact numeral_mem h N _
    · rw [arityAt_atom]
      exact numeral_mem h N _

structure Data (h : Model r classes) where
  marked : Set M
  marked_class : marked ∈ classes
  entry : M → M
  entry_class : h.ClassMap entry

namespace Data
variable {h} (d : Data h)
def markedSet (A : M) := h.classSection (h.classMap_second.preimage h d.marked_class) h.emptySet A
theorem mem_markedSet {A x : M} : r x (d.markedSet A) ↔ r x A ∧ x∈d.marked := by
  simp only [markedSet,h.mem_classSection,Set.mem_preimage,h.second_pair]
theorem markedSet_class {A : M → M} (cA : h.ClassMap A) : h.ClassMap (fun p => d.markedSet (A p)) :=
  h.classMap_classSection _ (h.classMap_const _) cA
end Data
end
end Cotorsion.GBC.Ineffable
