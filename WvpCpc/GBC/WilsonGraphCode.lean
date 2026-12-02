import WvpCpc.GBC.WilsonFinite

namespace Cotorsion.GBC.Wilson
universe u v
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
variable {X : Type v} {n : ℕ}
noncomputable section

/-- The internal vertex set, edge set, and color classes of a colored incidence graph. -/
structure GraphData (n : ℕ) (M : Type u) where
  vertices : M
  edges : M
  colors : Fin n → M

structure Presents (A : Colored n X) (D : GraphData n M) (c : X → M) : Prop where
  injective : Function.Injective c
  vertices : ∀ z, r z D.vertices ↔ ∃ x, c x = z
  edges : ∀ z, r z D.edges ↔ ∃ x y, A.edge x y ∧ z = h.opair (c x) (c y)
  colors : ∀ i z, r z (D.colors i) ↔ ∃ x, A.color x = i ∧ c x = z

def markVertex (i : Marker n) := h.opair h.emptySet (h.natOrdinal i.val)
def dataVertex (x : M) := h.opair (h.successor h.emptySet) x
def encodeVertex (c : X → M) : Vertex n X → M := Sum.elim (markVertex h) (fun x => dataVertex h (c x))

private theorem mark_injective : Function.Injective (markVertex (n := n) h) :=
  fun _ _ e => Fin.ext (h.natOrdinal_injective (h.opair_inj e).2)
private theorem mark_ne_data (i : Marker n) (x : M) : markVertex h i ≠ dataVertex h x :=
  fun eq => h.not_mem_empty _ (((h.opair_inj eq).1).symm ▸ (h.mem_successor h.emptySet h.emptySet).2 (Or.inl rfl))

theorem encodeVertex_injective {c : X → M} (hc : Function.Injective c) : Function.Injective (encodeVertex (n := n) h c) := by
  intro a b e
  cases a <;> cases b
  · exact congrArg Sum.inl (mark_injective h e)
  · exact (mark_ne_data h _ _ e).elim
  · exact (mark_ne_data h _ _ e.symm).elim
  · exact congrArg Sum.inr (hc (h.opair_inj e).2)

private def data_class : h.ClassMap (dataVertex h) := (h.classMap_const _).pair h h.classMap_id
private def edges_class : h.ClassMap (fun p => h.opair (dataVertex h (h.first p)) (dataVertex h (h.second p))) :=
  (h.classMap_first.comp h (data_class h)).pair h (h.classMap_second.comp h (data_class h))
private def base_class : h.ClassMap (fun x => h.opair (dataVertex h x) (markVertex (n := n) h 0)) :=
  (data_class h).pair h (h.classMap_const _)
private def label_class (i : Fin n) : h.ClassMap (fun x => h.opair (markVertex h (label i)) (dataVertex h x)) :=
  (h.classMap_const _).pair h (data_class h)

def markers (n : ℕ) := h.finiteUnion (fun i : Marker n => h.upair (markVertex h i) (markVertex h i))
def markerEdges (n : ℕ) := h.finiteUnion fun i : Marker n => h.finiteUnion fun j : Marker n =>
  if i < j then h.upair (h.opair (markVertex h i) (markVertex h j)) (h.opair (markVertex h i) (markVertex h j)) else h.emptySet

private theorem mem_markers (z : M) : r z (markers h n) ↔ ∃ i : Marker n, z = markVertex h i := by
  simp [markers,h.mem_finiteUnion]
private theorem mem_markerEdges (z : M) : r z (markerEdges h n) ↔ ∃ i j : Marker n, i < j ∧ z = h.opair (markVertex h i) (markVertex h j) := by
  simp only [markerEdges,h.mem_finiteUnion]
  apply exists_congr; intro i; apply exists_congr; intro j
  by_cases ij : i < j <;> simp [ij]

def graphVertices (D : GraphData n M) := h.unionPair (markers h n) (h.classImage (data_class h) D.vertices)
def graphEdges (D : GraphData n M) := h.unionPair (h.unionPair (markerEdges h n) (h.classImage (edges_class h) D.edges))
  (h.unionPair (h.classImage (base_class (n := n) h) D.vertices) (h.finiteUnion fun i => h.classImage (label_class h i) (D.colors i)))
def graphCode (D : GraphData n M) := h.opair (graphVertices h D) (graphEdges h D)

/-- The encoded plain graph is an ordinal class map whenever the input sets are ordinal class maps. -/
theorem classMap_graphCode {D : M → GraphData n M}
    (v : h.ClassMap (fun a => (D a).vertices)) (e : h.ClassMap (fun a => (D a).edges))
    (s : ∀ i, h.ClassMap (fun a => (D a).colors i)) : h.ClassMap (fun a => graphCode h (D a)) :=
  (h.classMap_unionPair (h.classMap_const _) (h.classMap_classImage (data_class h) v)).pair h
    (h.classMap_unionPair (h.classMap_unionPair (h.classMap_const _) (h.classMap_classImage (edges_class h) e))
      (h.classMap_unionPair (h.classMap_classImage (base_class (n := n) h) v)
        (h.classMap_finiteUnion (fun i => h.classMap_classImage (label_class h i) (s i)))))

namespace Presents
variable {h} {A : Colored n X} {D : GraphData n M} {c : X → M} (P : Presents h A D c)
include P

theorem vertices_iff (z : M) : r z (graphVertices h D) ↔ ∃ a : Vertex n X, encodeVertex h c a = z := by
  rw [graphVertices,h.mem_unionPair,mem_markers (n := n) h z,h.mem_classImage]
  constructor
  · rintro (⟨i,rfl⟩ | ⟨y,hy,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · obtain ⟨x,rfl⟩ := (P.vertices _).1 hy; exact ⟨.inr x,rfl⟩
  · rintro ⟨i,rfl⟩; cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr x => exact Or.inr ⟨c x,(P.vertices _).2 ⟨x,rfl⟩,rfl⟩

theorem edges_iff (z : M) : r z (graphEdges h D) ↔
    ∃ a b : Vertex n X, Edge A a b ∧ z = h.opair (encodeVertex h c a) (encodeVertex h c b) := by
  simp only [graphEdges,h.mem_unionPair,mem_markerEdges,h.mem_classImage,h.mem_finiteUnion]
  constructor
  · rintro ((⟨i,j,ij,rfl⟩ | ⟨e,he,rfl⟩) | (⟨y,hy,rfl⟩ | ⟨i,y,hy,rfl⟩))
    · exact ⟨.inl i,.inl j,ij,rfl⟩
    · obtain ⟨x,y,xy,rfl⟩ := (P.edges _).1 he
      exact ⟨.inr x,.inr y,xy,by simp [encodeVertex]⟩
    · obtain ⟨x,rfl⟩ := (P.vertices _).1 hy; exact ⟨.inr x,.inl 0,rfl,rfl⟩
    · obtain ⟨x,xi,rfl⟩ := (P.colors _ _).1 hy; exact ⟨.inl (label i),.inr x,congrArg label xi.symm,rfl⟩
  · rintro ⟨a,b,m,rfl⟩
    cases a with
    | inl i =>
      cases b with
      | inl j => exact Or.inl (Or.inl ⟨i,j,m,rfl⟩)
      | inr y => exact Or.inr (Or.inr ⟨A.color y,c y,(P.colors _ _).2 ⟨y,rfl,rfl⟩,m ▸ rfl⟩)
    | inr x =>
      cases b with
      | inl j => exact Or.inr (Or.inl ⟨c x,(P.vertices _).2 ⟨x,rfl⟩,m ▸ rfl⟩)
      | inr y => exact Or.inl (Or.inr ⟨h.opair (c x) (c y),(P.edges _).2 ⟨x,y,m,rfl⟩,by simp [encodeVertex]⟩)

theorem graph : IsGraph r (graphCode h D) := by
  refine ⟨_,_,h.is_opair _ _,fun z hz => ?_⟩
  obtain ⟨x,y,_,e⟩ := (P.edges_iff z).1 hz
  exact ⟨_,_,(P.vertices_iff _).2 ⟨x,rfl⟩,(P.vertices_iff _).2 ⟨y,rfl⟩,h.ordered_iff.2 e⟩

end Presents
end
end Cotorsion.GBC.Wilson
