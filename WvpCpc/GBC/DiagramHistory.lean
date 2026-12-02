import WvpCpc.GBC.Tables
import WvpCpc.GBC.LimitFormula

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

namespace Model
noncomputable section

private theorem membershipPairs_exists (d : M) : ∃ s, ∀ p, r p s ↔ ∃ x, r x d ∧ ∃ y, r y d ∧ r x y ∧ p = h.opair x y := by
  let q : Elementary 0 1 := .ex (.ex ((Elementary.mem 1 0).conj (.ordered 1 0 (Fin.succ (Fin.succ 0)))))
  obtain ⟨s,hs⟩ := h.separate q Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0 (h.product d d)
  refine ⟨s,fun p => (hs p).trans ?_⟩
  simp only [q,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize,Elementary.realize_ordered,h.ordered_iff]
  change (r p (h.product d d) ∧ ∃ x y, r x y ∧ p = h.opair x y) ↔ _
  constructor
  · rintro ⟨hd,x,y,e,rfl⟩
    exact ⟨x,(h.pair_mem_product.1 hd).1,y,(h.pair_mem_product.1 hd).2,e,rfl⟩
  · rintro ⟨x,hx,y,hy,e,rfl⟩
    exact ⟨h.pair_mem_product.2 ⟨hx,hy⟩,x,y,e,rfl⟩

def membershipPairs (d : M) := (h.membershipPairs_exists d).choose
theorem mem_membershipPairs {p d : M} :
    r p (h.membershipPairs d) ↔ ∃ x, r x d ∧ ∃ y, r y d ∧ r x y ∧ p = h.opair x y := (h.membershipPairs_exists d).choose_spec p

theorem pair_mem_membershipPairs {i j d : M} : r (h.opair i j) (h.membershipPairs d) ↔ r i d ∧ r j d ∧ r i j := by
  rw [h.mem_membershipPairs]
  constructor
  · rintro ⟨i',hi,j',hj,e,eq⟩
    obtain ⟨rfl,rfl⟩ := h.opair_inj eq
    exact ⟨hi,hj,e⟩
  · exact fun ⟨hi,hj,e⟩ => ⟨i,hi,j,hj,e,rfl⟩

theorem classMap_membershipPairs : h.ClassMap h.membershipPairs := by
  let v := Expr.var (A := ℕ)
  let q : SetFormula 0 := .all 2 (.iff (.mem (v 2) (v 0)) (.exIn 3 (v 1) (.exIn 4 (v 1)
    (.conj (.mem (v 3) (v 4)) (.eq (v 2) (.pair (v 3) (v 4)))))))
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula q Fin.elim0 (fun i => Fin.elim0 i) σ Fin.elim0
  intro s t
  simp [q,SetFormula.interpret,SetFormula.exIn,SetTerm.interpret,v,Function.update,σ]
  exact ⟨fun ee => h.extensional _ _ (fun z => (ee z).trans h.mem_membershipPairs.symm),fun e => e ▸ fun _ => h.mem_membershipPairs⟩

end
end Model

namespace InternalModule
noncomputable section

def readFields (a : M) : Fields M := ![h.first (h.first a),h.second (h.first a),h.first (h.second a),h.second (h.second a)]
@[simp] theorem readFields_code (X : Fields M) : readFields h (code h X) = X := by
  funext i
  fin_cases i <;> simp [readFields,code]

namespace Diagram

def node (X : Fields M) (F : M) := h.opair (InternalModule.code h X) F
def object (s i : M) := readFields h (h.first (h.value s i))
def leg (s i j : M) := h.value (h.second (h.value s j)) i

private def objectField (k : Fin 4) (p : M) := object h (h.first p) (h.second p) k
private def arrowField (p : M) := leg h (h.first p) (h.first (h.second p)) (h.second (h.second p))

private theorem classMap_objectField (k : Fin 4) : h.ClassMap (objectField h k) := by
  have g := (Model.ClassMap.apply h h.classMap_first h.classMap_second).comp h h.classMap_first
  have gl := g.comp h h.classMap_first
  have gr := g.comp h h.classMap_second
  fin_cases k
  · exact gl.comp h h.classMap_first
  · exact gl.comp h h.classMap_second
  · exact gr.comp h h.classMap_first
  · exact gr.comp h h.classMap_second

private theorem classMap_arrowField : h.ClassMap (arrowField h) := by
  have j := h.classMap_second.comp h h.classMap_second
  have i := h.classMap_second.comp h h.classMap_first
  have p := (Model.ClassMap.apply h h.classMap_first j).comp h h.classMap_second
  exact Model.ClassMap.apply h p i

private def fieldTable (s : M) (k : Fin 4) := h.table (objectField h k) (classMap_objectField h k) s (h.domain s)

/-- The diagram on the domain of a set history. A value of the history is the pair of its object and its earlier maps. -/
def ofHistory (s : M) : Diagram M :=
  ⟨h.domain s,fieldTable h s 0,fieldTable h s 1,fieldTable h s 2,fieldTable h s 3,h.membershipPairs (h.domain s),
    h.table (arrowField h) (classMap_arrowField h) s (h.membershipPairs (h.domain s))⟩

theorem classMap_ofHistory : h.ClassMap (fun s => (ofHistory h s).code h) := by
  have F (k : Fin 4) := Model.ClassMap.table h (classMap_objectField h k) h.classMap_domain
  have E := h.classMap_domain.comp h h.classMap_membershipPairs
  have P := Model.ClassMap.table h (classMap_arrowField h) E
  exact h.classMap_domain.pair h ((F 0).pair h ((F 1).pair h ((F 2).pair h ((F 3).pair h (E.pair h P)))))

private theorem fieldTable_val {s i : M} (hi : r i (h.domain s)) (k : Fin 4) : h.value (fieldTable h s k) i = object h s i k := by
  rw [fieldTable,h.table_val _ _ _ _ hi]
  simp [objectField]

theorem ofHistory_stage {s i : M} (hi : r i (h.domain s)) : (ofHistory h s).stage h i = object h s i := by
  funext k
  fin_cases k <;> exact fieldTable_val h hi _

theorem ofHistory_transition {s i j : M} (hi : r i (h.domain s)) (hj : r j (h.domain s)) (e : r i j) :
    (ofHistory h s).transition h i j = leg h s i j := by
  have he := h.pair_mem_membershipPairs.2 ⟨hi,hj,e⟩
  simp [transition,ofHistory,h.table_val _ _ _ _ he,arrowField]

/-- The internal right-module diagram and its transition maps are recovered from a single set history. -/
theorem ofHistory_wellFormed {R : RingFields M} {s : M}
    (H : ∀ i, r i (h.domain s) → RightModule h R (object h s i))
    (P : ∀ i, r i (h.domain s) → ∀ j, r j (h.domain s) → r i j → Linear h (R 0) (object h s j) (object h s i) (leg h s i j)) :
    (ofHistory h s).WellFormed h R := by
  refine ⟨fun i hi => (ofHistory_stage h hi) ▸ H i hi,fun i hi j hj he => ?_⟩
  have e := (h.pair_mem_membershipPairs.1 he).2.2
  rw [ofHistory_stage h hi,ofHistory_stage h hj,ofHistory_transition h hi hj e]
  exact P i hi j hj e

end Diagram
end
end InternalModule
end Cotorsion.GBC
