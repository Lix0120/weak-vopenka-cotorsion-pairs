import WvpCpc.GBC.RelationGraph

namespace Cotorsion.GBC.Wilson.RelStructure
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {s l d : ℕ} {σ : Fin l → Fin d → Fin s} {A B : RelStructure h σ}
noncomputable section

def mapTuple (h : Model r classes) (σ : Fin l → Fin d → Fin s) (f : Fin s → M) (i : Fin l) (t : M) :=
  h.tupleCode (fun j => h.value (f (σ i j)) (h.tupleEntry j t))

structure IsHom (A B : RelStructure h σ) (f : Fin s → M) : Prop where
  func : ∀ i, IsFunction r (A.carrier i) (B.carrier i) (f i)
  rel : ∀ i t, r t (A.relation i) → r (mapTuple h σ f i t) (B.relation i)

def mapArg (h : Model r classes) (σ : Fin l → Fin d → Fin s) (f : Fin s → M) : Kind s l d → M → M
  | .inl i => h.value (f i)
  | .inr (.inl i) => mapTuple h σ f i
  | .inr (.inr (i,_)) => mapTuple h σ f i

private theorem mapArg_class (f : Fin s → M) (k : Kind s l d) : h.ClassMap (mapArg h σ f k) := by
  have cl (i : Fin l) : h.ClassMap (mapTuple h σ f i) :=
    h.classMap_tupleCode (fun j => Model.ClassMap.apply h (h.classMap_const _) (h.classMap_tupleEntry j))
  rcases k with i | i | ⟨i,j⟩
  · exact Model.ClassMap.apply h (h.classMap_const _) h.classMap_id
  · exact cl i
  · exact cl i

private theorem mapArg_mem {f : Fin s → M} (F : IsHom A B f) (k : Kind s l d) {x : M} (hx : r x (A.fiber k)) :
    r (mapArg h σ f k x) (B.fiber k) := by
  rcases k with i | i | ⟨i,j⟩
  · exact h.value_mem (F.func i) hx
  · exact F.rel i x hx
  · exact F.rel i x hx

private theorem row_class (f : Fin s → M) (k : Kind s l d) :
    h.ClassMap (fun x => h.opair (tag h k x) (tag h k (mapArg h σ f k x))) :=
  (tag_class k).pair h ((mapArg_class f k).comp h (tag_class k))

def extend (A : RelStructure h σ) (f : Fin s → M) : M :=
  h.finiteUnion fun i => h.classImage (row_class (σ := σ) f (index.symm i)) (A.fiber (index.symm i))

theorem mem_extend {f : Fin s → M} {z : M} :
    r z (A.extend f) ↔ ∃ k x, r x (A.fiber k) ∧ h.opair (tag h k x) (tag h k (mapArg h σ f k x)) = z := by
  simp only [extend,h.mem_finiteUnion,h.mem_classImage]
  exact ⟨fun ⟨i,x,hx,e⟩ => ⟨_,x,hx,e⟩,fun ⟨k,x,hx,e⟩ => ⟨index k,x,by simpa using hx,by simpa using e⟩⟩

theorem tag_vertex (A : RelStructure h σ) (k : Kind s l d) {x : M} (hx : r x (A.fiber k)) :
    r (tag h k x) A.graph.vertices := (A.presents.vertices _).2 ⟨⟨k,x,hx⟩,rfl⟩

theorem extend_function {f : Fin s → M} (F : IsHom A B f) : IsFunction r A.graph.vertices B.graph.vertices (A.extend f) := by
  constructor
  · intro z hz
    obtain ⟨k,x,hx,rfl⟩ := mem_extend.1 hz
    exact ⟨_,_,A.tag_vertex _ hx,B.tag_vertex _ (mapArg_mem F k hx),h.is_opair _ _⟩
  · intro a ha
    obtain ⟨⟨k,x,hx⟩,rfl⟩ := (A.presents.vertices _).1 ha
    refine ⟨_,h.graphEntry_iff.2 (mem_extend.2 ⟨k,x,hx,rfl⟩),?_⟩
    intro b hb
    obtain ⟨k',x',_,e⟩ := mem_extend.1 (h.graphEntry_iff.1 hb)
    obtain ⟨e1,e2⟩ := h.opair_inj e
    obtain ⟨rfl,rfl⟩ := tag_inj.1 e1
    exact e2.symm

def Matches (A : RelStructure h σ) (f : Fin s → M) (g : M) :=
  ∀ k x, r x (A.fiber k) → h.value g (tag h k x) = tag h k (mapArg h σ f k x)

theorem extend_matches {f : Fin s → M} (F : IsHom A B f) : A.Matches f (A.extend f) :=
  fun k x hx => h.value_eq_of_entry (extend_function F) (A.tag_vertex k hx) (h.graphEntry_iff.2 (mem_extend.2 ⟨k,x,hx,rfl⟩))

theorem extend_hom {f : Fin s → M} (F : IsHom A B f) : IsColoredHom h A.graph B.graph (A.extend f) := by
  refine ⟨extend_function F,?_,?_⟩
  · intro x y e
    obtain ⟨a,b,edge,eq⟩ := (A.presents.edges _).1 e
    obtain ⟨rfl,rfl⟩ := h.opair_inj eq
    change r (h.opair (h.value _ (tag h a.1 a.2.1)) (h.value _ (tag h b.1 b.2.1))) _
    rw [extend_matches F _ _ a.2.2,extend_matches F _ _ b.2.2]
    cases edge with
    | rel i j ht => exact (B.rel_slot_edge i j _ _).2 ⟨F.rel i _ ht,rfl⟩
    | slot i j ht => exact (B.slot_data_edge i j _ _).2 ⟨F.rel i _ ht,h.tupleEntry_code _ j⟩
  · intro i x hx
    obtain ⟨k,rfl⟩ := index.surjective i
    obtain ⟨a,ha,rfl⟩ := (A.mem_color k _).1 hx
    exact (B.mem_color k _).2 ⟨_,mapArg_mem F k ha,(extend_matches F k a ha).symm⟩

private def imageArg (h : Model r classes) (g : M) (k : Kind s l d) (x : M) := h.second (h.value g (tag h k x))

private theorem imageArg_class (g : M) (k : Kind s l d) : h.ClassMap (imageArg h g k) :=
  (Model.ClassMap.apply h (h.classMap_const g) (tag_class k)).comp h h.classMap_second

private theorem on_color {g : M} (H : IsColoredHom h A.graph B.graph g) (k : Kind s l d) {x : M} (hx : r x (A.fiber k)) :
    r (imageArg h g k x) (B.fiber k) ∧ h.value g (tag h k x) = tag h k (imageArg h g k x) := by
  obtain ⟨z,hz,e⟩ := (B.mem_color k _).1 (H.2.2 _ _ ((A.mem_color k _).2 ⟨x,hx,rfl⟩))
  have eq : imageArg h g k x = z := (congrArg h.second e.symm).trans (h.second_pair _ _)
  exact ⟨eq ▸ hz,eq ▸ e.symm⟩

private def restrictSort (A : RelStructure h σ) (g : M) (i : Fin s) :=
  h.table _ (h.classMap_second.comp h (imageArg_class g (sortKind s l d i))) h.emptySet (A.carrier i)

private theorem sort_value (g : M) (i : Fin s) {x : M} (hx : r x (A.carrier i)) :
    h.value (A.restrictSort g i) x = imageArg h g (sortKind s l d i) x := by simp [restrictSort,h.table_val _ _ _ _ hx]

private theorem sort_function {g : M} (H : IsColoredHom h A.graph B.graph g) (i : Fin s) :
    IsFunction r (A.carrier i) (B.carrier i) (A.restrictSort g i) := by
  obtain ⟨_,f,_⟩ := h.table_function (h.classMap_second.comp h (imageArg_class g (sortKind s l d i))) h.emptySet (A.carrier i)
  exact h.IsFunction_of_values f (fun x hx => sort_value g i hx ▸ (on_color H (sortKind s l d i) hx).1)

theorem restrict_hom {g : M} (H : IsColoredHom h A.graph B.graph g) :
    ∃ f, IsHom A B f ∧ A.Matches f g := by
  let f := A.restrictSort g
  have tuple {i : Fin l} {t : M} (ht : r t (A.relation i)) :
      mapTuple h σ f i t = imageArg h g (relKind s l d i) t ∧
      ∀ j, imageArg h g (relKind s l d i) t = imageArg h g (slotKind s l d i j) t := by
    have rr := on_color H (relKind s l d i) ht
    have slots (j : Fin d) := on_color H (slotKind s l d i j) ht
    have eq (j : Fin d) : imageArg h g (relKind s l d i) t = imageArg h g (slotKind s l d i j) t := by
      have e := H.2.1 _ _ ((A.rel_slot_edge i j t t).2 ⟨ht,rfl⟩)
      rw [rr.2,(slots j).2] at e
      exact ((B.rel_slot_edge i j _ _).1 e).2
    refine ⟨?_,eq⟩
    rw [← B.code_entries (i := i) rr.1]
    apply congrArg h.tupleCode
    funext j
    have m := A.entry_mem ht j
    have e := H.2.1 _ _ ((A.slot_data_edge i j t _).2 ⟨ht,rfl⟩)
    rw [(slots j).2,(on_color H (sortKind s l d (σ i j)) m).2] at e
    exact (sort_value g _ m).trans (((B.slot_data_edge i j _ _).1 e).2.symm.trans (congrArg (h.tupleEntry j) (eq j).symm))
  refine ⟨f,⟨sort_function H,fun i t ht => (tuple ht).1 ▸ (on_color H (relKind s l d i) ht).1⟩,?_⟩
  intro k x hx
  have val := (on_color H k hx).2
  apply val.trans
  apply congrArg (tag h k)
  rcases k with i | i | ⟨i,j⟩
  · exact (sort_value g i hx).symm
  · exact (tuple hx).1.symm
  · exact ((tuple hx).2 j).symm.trans (tuple hx).1.symm

theorem unique_graph {f : Fin s → M} {g g' : M} (H : IsColoredHom h A.graph B.graph g)
    (H' : IsColoredHom h A.graph B.graph g') (hg : A.Matches f g) (hg' : A.Matches f g') : g = g' := by
  apply h.function_ext H.1 H'.1
  intro x hx
  obtain ⟨⟨k,a,ha⟩,rfl⟩ := (A.presents.vertices _).1 hx
  exact (hg k a ha).trans (hg' k a ha).symm

end
end Cotorsion.GBC.Wilson.RelStructure
