import WvpCpc.GBC.RelationTuples
import WvpCpc.GBC.WilsonGraphHom

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {s l d : ℕ} {σ : Fin l → Fin d → Fin s}
noncomputable section

/-- A finite many-sorted relational signature with a common tuple length. -/
structure RelStructure (h : Model r classes) (σ : Fin l → Fin d → Fin s) where
  carrier : Fin s → M
  relation : Fin l → M
  typed : ∀ i, SubsetOf r (relation i) (h.tupleSet (fun j => carrier (σ i j)))

namespace RelStructure
variable (A : RelStructure h σ)

abbrev Kind (s l d : ℕ) := Fin s ⊕ (Fin l ⊕ (Fin l × Fin d))
abbrev sortKind (s l d : ℕ) (i : Fin s) : Kind s l d := .inl i
abbrev relKind (s l d : ℕ) (i : Fin l) : Kind s l d := .inr (.inl i)
abbrev slotKind (s l d : ℕ) (i : Fin l) (j : Fin d) : Kind s l d := .inr (.inr (i,j))

def index := Fintype.equivFin (Kind s l d)
def tag (h : Model r classes) (k : Kind s l d) (x : M) : M := h.opair (h.natOrdinal (index k).val) x
theorem tag_inj {i j : Kind s l d} {x y : M} : tag h i x = tag h j y ↔ i = j ∧ x = y := by
  constructor
  · intro e
    exact ⟨index.injective (Fin.ext (h.natOrdinal_injective (h.opair_inj e).1)),(h.opair_inj e).2⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem tag_class (k : Kind s l d) : h.ClassMap (tag h k) := (h.classMap_const _).pair h h.classMap_id

def fiber : Kind s l d → M
  | .inl i => A.carrier i
  | .inr (.inl i) => A.relation i
  | .inr (.inr (i,_)) => A.relation i

theorem entry_mem {i : Fin l} {t : M} (ht : r t (A.relation i)) (j : Fin d) :
    r (h.tupleEntry j t) (A.carrier (σ i j)) := by
  obtain ⟨v,hv,rfl⟩ := (h.mem_tupleSet _ _).1 (A.typed i t ht)
  simpa using hv j

theorem code_entries {i : Fin l} {t : M} (ht : r t (A.relation i)) :
    h.tupleCode (fun j : Fin d => h.tupleEntry j t) = t := by
  obtain ⟨v,_,rfl⟩ := (h.mem_tupleSet _ _).1 (A.typed i t ht)
  simp

abbrev Node := (k : Kind s l d) × {x : M // r x (A.fiber k)}
def encode (x : A.Node) := tag h x.1 x.2.1
theorem encode_injective : Function.Injective A.encode := by
  rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ e
  obtain ⟨rfl,rfl⟩ := tag_inj.1 e
  rfl

def dataNode (i : Fin s) {x : M} (hx : r x (A.carrier i)) : A.Node := ⟨.inl i,x,hx⟩
def relNode (i : Fin l) {t : M} (ht : r t (A.relation i)) : A.Node := ⟨.inr (.inl i),t,ht⟩
def slotNode (i : Fin l) (j : Fin d) {t : M} (ht : r t (A.relation i)) : A.Node := ⟨.inr (.inr (i,j)),t,ht⟩

inductive Incidence : A.Node → A.Node → Prop
  | rel (i : Fin l) (j : Fin d) {t : M} (ht : r t (A.relation i)) :
      Incidence (A.relNode i ht) (A.slotNode i j ht)
  | slot (i : Fin l) (j : Fin d) {t : M} (ht : r t (A.relation i)) :
      Incidence (A.slotNode i j ht) (A.dataNode (σ i j) (A.entry_mem ht j))

def colored : Colored (Fintype.card (Kind s l d)) A.Node where
  edge := A.Incidence
  color x := index x.1
  level x := match x.1 with
    | .inl _ => 2
    | .inr (.inl _) => 0
    | .inr (.inr _) => 1
  increasing := by
    rintro _ _ edge
    cases edge
    · exact (by decide : (0 : Fin 3) < 1)
    · exact (by decide : (1 : Fin 3) < 2)

def colors (i : Fin (Fintype.card (Kind s l d))) : M :=
  h.classImage (tag_class (index.symm i)) (A.fiber (index.symm i))

def relEdge (h : Model r classes) (i : Fin l) (j : Fin d) (t : M) :=
  h.opair (tag h (relKind s l d i) t) (tag h (slotKind s l d i j) t)
def slotEdge (h : Model r classes) (σ : Fin l → Fin d → Fin s) (i : Fin l) (j : Fin d) (t : M) :=
  h.opair (tag h (slotKind s l d i j) t) (tag h (sortKind s l d (σ i j)) (h.tupleEntry j t))

theorem relEdge_class (i : Fin l) (j : Fin d) : h.ClassMap (relEdge (s := s) h i j) :=
  (tag_class _).pair h (tag_class _)
theorem slotEdge_class (i : Fin l) (j : Fin d) : h.ClassMap (slotEdge h σ i j) :=
  (tag_class _).pair h ((h.classMap_tupleEntry j).comp h (tag_class _))

def graph : GraphData (Fintype.card (Kind s l d)) M where
  vertices := h.finiteUnion A.colors
  colors := A.colors
  edges := h.finiteUnion fun i => h.finiteUnion fun j => h.unionPair
    (h.classImage (relEdge_class (s := s) i j) (A.relation i))
    (h.classImage (slotEdge_class (σ := σ) i j) (A.relation i))

theorem mem_color (k : Kind s l d) (z : M) :
    r z (A.colors (index k)) ↔ ∃ x, r x (A.fiber k) ∧ tag h k x = z := by
  simp only [colors,Equiv.symm_apply_apply,h.mem_classImage]

theorem presents : Presents h A.colored A.graph A.encode where
  injective := A.encode_injective
  colors i z := by
    obtain ⟨k,rfl⟩ := index.surjective i
    rw [show A.graph.colors (index k) = A.colors (index k) from rfl,A.mem_color]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨k,x,hx⟩,rfl,rfl⟩
    · rintro ⟨⟨k',x,hx⟩,col,rfl⟩
      obtain rfl : k' = k := index.injective col
      exact ⟨x,hx,rfl⟩
  vertices z := by
    rw [show A.graph.vertices = h.finiteUnion A.colors from rfl,h.mem_finiteUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨k,rfl⟩ := index.surjective i
      obtain ⟨x,hx,rfl⟩ := (A.mem_color k z).1 hi
      exact ⟨⟨k,x,hx⟩,rfl⟩
    · rintro ⟨⟨k,x,hx⟩,rfl⟩
      exact ⟨index k,(A.mem_color k _).2 ⟨x,hx,rfl⟩⟩
  edges z := by
    simp only [graph,h.mem_finiteUnion,h.mem_unionPair,h.mem_classImage]
    constructor
    · rintro ⟨i,j,⟨t,ht,rfl⟩|⟨t,ht,rfl⟩⟩
      · exact ⟨_,_,Incidence.rel i j ht,rfl⟩
      · exact ⟨_,_,Incidence.slot i j ht,rfl⟩
    · rintro ⟨x,y,edge,rfl⟩
      cases edge with
      | rel i j ht => exact ⟨i,j,Or.inl ⟨_,ht,rfl⟩⟩
      | slot i j ht => exact ⟨i,j,Or.inr ⟨_,ht,rfl⟩⟩

theorem rel_slot_edge (i : Fin l) (j : Fin d) (t u : M) :
    r (h.opair (tag h (relKind s l d i) t) (tag h (slotKind s l d i j) u)) A.graph.edges ↔
      r t (A.relation i) ∧ t = u := by
  simp only [graph,h.mem_finiteUnion,h.mem_unionPair,h.mem_classImage,relEdge,slotEdge]
  constructor
  · rintro ⟨k,m,⟨v,hv,e⟩|⟨v,_,e⟩⟩
    · obtain ⟨a,b⟩ := h.opair_inj e
      obtain ⟨idx,rfl⟩ := tag_inj.1 a
      obtain rfl : k = i := Sum.inl.inj (Sum.inr.inj idx)
      exact ⟨hv,(tag_inj.1 b).2⟩
    · exact (Sum.noConfusion (Sum.inr.inj (tag_inj.1 (h.opair_inj e).1).1))
  · rintro ⟨ht,rfl⟩; exact ⟨i,j,Or.inl ⟨_,ht,rfl⟩⟩

theorem slot_data_edge (i : Fin l) (j : Fin d) (t x : M) :
    r (h.opair (tag h (slotKind s l d i j) t) (tag h (sortKind s l d (σ i j)) x)) A.graph.edges ↔
      r t (A.relation i) ∧ h.tupleEntry j t = x := by
  simp only [graph,h.mem_finiteUnion,h.mem_unionPair,h.mem_classImage,relEdge,slotEdge]
  constructor
  · rintro ⟨k,m,⟨v,_,e⟩|⟨v,hv,e⟩⟩
    · exact (Sum.noConfusion (Sum.inr.inj (tag_inj.1 (h.opair_inj e).1).1))
    · obtain ⟨a,b⟩ := h.opair_inj e
      obtain ⟨idx,rfl⟩ := tag_inj.1 a
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj idx))
      exact ⟨hv,(tag_inj.1 b).2⟩
  · rintro ⟨ht,rfl⟩; exact ⟨i,j,Or.inr ⟨_,ht,rfl⟩⟩

variable {Z : M → RelStructure h σ}
theorem fiber_class (cs : ∀ i, h.ClassMap (fun z => (Z z).carrier i))
    (cr : ∀ i, h.ClassMap (fun z => (Z z).relation i)) (k : Kind s l d) :
    h.ClassMap (fun z => (Z z).fiber k) := by
  rcases k with i | i | ⟨i,j⟩
  · exact cs i
  · exact cr i
  · exact cr i

theorem colors_class (cs : ∀ i, h.ClassMap (fun z => (Z z).carrier i))
    (cr : ∀ i, h.ClassMap (fun z => (Z z).relation i)) (i) : h.ClassMap (fun z => (Z z).colors i) :=
  h.classMap_classImage _ (fiber_class cs cr _)

theorem vertices_class (cs : ∀ i, h.ClassMap (fun z => (Z z).carrier i))
    (cr : ∀ i, h.ClassMap (fun z => (Z z).relation i)) : h.ClassMap (fun z => (Z z).graph.vertices) :=
  h.classMap_finiteUnion (colors_class cs cr)

theorem edges_class (cr : ∀ i, h.ClassMap (fun z => (Z z).relation i)) : h.ClassMap (fun z => (Z z).graph.edges) :=
  h.classMap_finiteUnion fun i => h.classMap_finiteUnion fun _ =>
    h.classMap_unionPair (h.classMap_classImage _ (cr i)) (h.classMap_classImage _ (cr i))

end RelStructure
end
end Cotorsion.GBC.Wilson
