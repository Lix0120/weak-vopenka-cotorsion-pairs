import WvpCpc.GBC.Recursion

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

def SubsetOf (r : M → M → Prop) (x y : M) : Prop := ∀ a, r a x → r a y

def HierarchyMember (r : M → M → Prop) (s y : M) : Prop := ∃ i v, GraphEntry r s i v ∧ SubsetOf r y v

def HierarchyStep (r : M → M → Prop) (s t : M) : Prop := ∀ y, r y t ↔ HierarchyMember r s y

namespace Elementary
variable {k n : ℕ} (r : M → M → Prop) (K : Fin k → Set M) (v : Fin n → M)

def subsetOf (x y : Fin n) : Elementary k n := all ((mem 0 x.succ).imp (mem 0 y.succ))
def hierarchyMember (s y : Fin n) : Elementary k n := ex (ex ((entry s.succ.succ 1 0).conj (subsetOf y.succ.succ 0)))
def hierarchyStep (s t : Fin n) : Elementary k n := all ((mem 0 t.succ).iff (hierarchyMember s.succ 0))
def hierarchyGraph (p : Fin n) : Elementary k n := ex (ex ((ordered 1 0 p.succ.succ).conj (hierarchyStep 1 0)))

@[simp] theorem realize_subsetOf (x y : Fin n) : (subsetOf x y).realize r K v ↔ SubsetOf r (v x) (v y) := by simp [subsetOf,SubsetOf,realize]
@[simp] theorem realize_hierarchyMember (s y : Fin n) : (hierarchyMember s y).realize r K v ↔ HierarchyMember r (v s) (v y) := by simp [hierarchyMember,HierarchyMember]
@[simp] theorem realize_hierarchyStep (s t : Fin n) : (hierarchyStep s t).realize r K v ↔ HierarchyStep r (v s) (v t) := by simp [hierarchyStep,HierarchyStep,realize]
@[simp] theorem realize_hierarchyGraph (p : Fin n) : (hierarchyGraph p).realize r K v ↔ ∃ s t,OrderedPair r s t (v p) ∧ HierarchyStep r s t := by simp [hierarchyGraph]

end Elementary

structure CumulativeHierarchy (r : M → M → Prop) (V : Set M) : Prop where
  domain : ∀ p ∈ V, ∃ a y, OrdinalIn r a ∧ OrderedPair r a y p
  total : ∀ a, OrdinalIn r a → ∃! v, Rel r V a v
  step : ∀ a, OrdinalIn r a → ∀ v, Rel r V a v → ∀ y, r y v ↔
    ∃ i, r i a ∧ ∃ w, Rel r V i w ∧ SubsetOf r y w

namespace Model
variable (h : Model r classes)
noncomputable section

def unionSet (a : M) : M := (h.union a).choose
@[simp] theorem mem_unionSet (a y : M) : r y (h.unionSet a) ↔ ∃ z, r z a ∧ r y z := (h.union a).choose_spec y

def powerSet (a : M) : M := (h.powerset a).choose
@[simp] theorem mem_powerSet (a y : M) : r y (h.powerSet a) ↔ SubsetOf r y a := (h.powerset a).choose_spec y

include h in
private theorem hierarchyBound {s y : M} (hy : HierarchyMember r s y) : r y (h.powerSet (h.unionSet (h.unionSet (h.unionSet s)))) := by
  obtain ⟨i,z,hz,hs⟩ := hy
  have hz' : r z (h.unionSet (h.unionSet s)) := (h.mem_unionSet _ _).2
    ⟨h.upair i z,(h.mem_unionSet _ _).2 ⟨h.opair i z,h.graphEntry_iff.1 hz,h.mem_upair.2 (Or.inr rfl)⟩,h.mem_upair.2 (Or.inr rfl)⟩
  exact (h.mem_powerSet _ _).2 (fun t ht => (h.mem_unionSet _ _).2 ⟨z,hz',hs t ht⟩)

include h in
theorem hierarchyStep_total (s : M) : ∃! t, HierarchyStep r s t := by
  let φ : Elementary 0 2 := Elementary.hierarchyMember 1 0
  obtain ⟨t,ht⟩ := h.separate φ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) ![s]
    (h.powerSet (h.unionSet (h.unionSet (h.unionSet s))))
  have H (y : M) : r y t ↔ HierarchyMember r s y := by
    have e := ht y
    simp only [φ,Elementary.realize_hierarchyMember,Fin.cons_one,Fin.cons_zero,Matrix.cons_val_zero] at e
    exact e.trans ⟨And.right,fun hy => ⟨h.hierarchyBound hy,hy⟩⟩
  exact ⟨t,H,fun b hb => h.extensional b t (fun y => (hb y).trans (H y).symm)⟩

include h in
theorem cumulativeHierarchy : ∃ V ∈ classes, CumulativeHierarchy r V := by
  let φ : Elementary 0 1 := Elementary.hierarchyGraph 0
  let K : Fin 0 → Set M := Fin.elim0
  let v : Fin 0 → M := Fin.elim0
  let F := φ.classOf r K v
  have hf : F ∈ classes := h.comprehension φ K (fun i => Fin.elim0 i) v
  have e (s t : M) : Rel r F s t ↔ HierarchyStep r s t := by
    rw [h.rel_iff]
    change φ.realize r K (Fin.cons (h.opair s t) v) ↔ _
    simp only [φ,Elementary.realize_hierarchyGraph,Fin.cons_zero,h.ordered_iff]
    constructor
    · rintro ⟨x,y,he,hx⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj he
      exact hx
    · exact fun hx => ⟨s,t,rfl,hx⟩
  obtain ⟨V,hV,hd,H⟩ := h.classRecursion hf (fun s => by simpa only [e] using h.hierarchyStep_total s)
  refine ⟨V,hV,hd,fun a ha => (H a ha).1,?_⟩
  intro a ha b hb y
  obtain ⟨s,hs,he⟩ := (H a ha).2
  rw [(e s b).1 ((he b).1 hb) y]
  constructor
  · rintro ⟨i,w,hw,hy⟩
    obtain ⟨hG,hi⟩ := (hs _).1 (h.graphEntry_iff.1 hw)
    exact ⟨i,h.inDomain_opair.1 hi,w,(h.rel_iff V).2 hG,hy⟩
  · rintro ⟨i,hi,w,hw,hy⟩
    exact ⟨i,w,h.graphEntry_iff.2 ((hs _).2 ⟨(h.rel_iff V).1 hw,h.inDomain_opair.2 hi⟩),hy⟩

end
end Model
end Cotorsion.GBC
