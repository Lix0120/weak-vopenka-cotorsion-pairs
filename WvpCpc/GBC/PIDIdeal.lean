import WvpCpc.GBC.PIDFinite

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A P-ideal of countable subsets of D. -/
structure PIdeal (N : NaturalNumbers h) (D J : M) : Prop where
  typed : SubsetOf r J (h.powerSet D)
  countable : ∀ a, r a J → CardLE h a N.set
  finite : ∀ a, SubsetOf r a D → N.IsFinite a → r a J
  lower : ∀ a b, SubsetOf r a b → r b J → r a J
  union : ∀ a, r a J → ∀ b, r b J → r (h.unionPair a b) J
  diagonal : ∀ f, IsFunction r N.set J f → ∃ b, r b J ∧ ∀ n, r n N.set → N.IsFinite (h.diffSet (h.value f n) b)

/-- The P-ideal dichotomy on D. -/
def PID (N : NaturalNumbers h) (D : M) := ∀ J, PIdeal N D J →
  (∃ Y, SubsetOf r Y D ∧ ¬CardLE h Y N.set ∧ ∀ a, SubsetOf r a Y → CardLE h a N.set → r a J) ∨
  ∃ f, IsFunction r N.set (h.powerSet D) f ∧ (∀ x, r x D → ∃ n, r n N.set ∧ r x (h.value f n)) ∧
    ∀ n, r n N.set → ∀ a, SubsetOf r a (h.value f n) → r a J → N.IsFinite a

variable (N : NaturalNumbers h) {D c : M}
private theorem row_test (c : M) : {p | SubsetOf r (h.second p) (h.second (h.first p)) ∧
    SubsetOf r (color (h:=h) c (h.second p) (h.second (h.first p))) (h.first (h.first p))} ∈ classes := by
  let E := h.classMap_first.comp h h.classMap_second
  exact h.class_conj (h.subset_class h.classMap_second E) (h.subset_class
    ((h.classMap_const c).apply h (h.classMap_second.pair h E)) (h.classMap_first.comp h h.classMap_first))

def colorRow (h : Model r classes) (D c n E : M) := h.classSection (row_test (h:=h) c) (h.opair n E) D

theorem mem_colorRow {n E x : M} : r x (colorRow h D c n E) ↔
    r x D ∧ SubsetOf r x E ∧ SubsetOf r (color (h:=h) c x E) n := by
  simp only [colorRow,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

theorem colorRow_class {n E : M → M} (cn : h.ClassMap n) (cE : h.ClassMap E) :
    h.ClassMap (fun z => colorRow h D c (n z) (E z)) := h.classMap_classSection _ (cn.pair h cE) (h.classMap_const D)

private theorem trace_class (D c : M) : {a | CardLE h a N.set ∧ ∀ E, r E D → ∀ n, r n N.set →
    N.IsFinite (h.interSet a (colorRow h D c n E))} ∈ classes := by
  apply h.class_conj (CardLE.definable h.classMap_id (h.classMap_const N.set))
  apply h.all_mem_class (h.classMap_const D)
  apply h.all_mem_class (h.classMap_const N.set)
  exact N.isFinite_class (h.classMap_interSet (h.classMap_first.comp h h.classMap_first)
    (colorRow_class h.classMap_second (h.classMap_first.comp h h.classMap_second)))

def traceIdeal (D c : M) := (h.separation _ (trace_class N D c) (h.powerSet D)).choose

theorem mem_traceIdeal {a : M} : r a (traceIdeal N D c) ↔ SubsetOf r a D ∧ CardLE h a N.set ∧
    ∀ E, r E D → ∀ n, r n N.set → N.IsFinite (h.interSet a (colorRow h D c n E)) := by
  rw [traceIdeal,(h.separation _ (trace_class N D c) _).choose_spec,h.mem_powerSet]
  rfl

variable (fc : IsFunction r (h.product D D) N.set c) (dir : Directed (r:=r) D)
variable (tri : ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k → Triangle (h:=h) c i j k)

include fc dir tri in
theorem traceIdeal_at_bound {a E : M} (sub : SubsetOf r a D) (cnt : CardLE h a N.set) (eD : r E D)
    (bound : ∀ x, r x a → SubsetOf r x E) : r a (traceIdeal N D c) ↔
    ∀ n, r n N.set → N.IsFinite (h.interSet a (colorRow h D c n E)) := by
  refine ⟨fun m => ((mem_traceIdeal N).1 m).2.2 E eD,fun fin => (mem_traceIdeal N).2 ⟨sub,cnt,?_⟩⟩
  intro C cd n mn
  obtain ⟨t,mt,ct,et⟩ := dir C cd E eD
  obtain ⟨v,mv,nv,cv⟩ := N.max_bound mn (h.value_mem fc (h.pair_mem_product.2 ⟨cd,mt⟩))
  obtain ⟨w,mw,vw,ew⟩ := N.max_bound mv (h.value_mem fc (h.pair_mem_product.2 ⟨eD,mt⟩))
  apply (fin w mw).subset N
  intro x mx
  obtain ⟨ma,row⟩ := h.mem_interSet.1 mx
  obtain ⟨xd,xc,col⟩ := mem_colorRow.1 row
  have xe := bound x ma
  refine h.mem_interSet.2 ⟨ma,mem_colorRow.2 ⟨sub x ma,xe,?_⟩⟩
  intro i mi
  rcases h.mem_unionPair.1 ((tri x xd E eD t mt xe et).2 i mi) with m | m
  · exact vw _ ((h.mem_unionPair.1 ((tri x xd C cd t mt xc ct).1 i m)).elim (fun z => nv i (col i z)) (cv i))
  · exact ew i m

include fc dir tri in
theorem traceIdeal_pIdeal (upper : ∀ a, SubsetOf r a D → CardLE h a N.set → ∃ E, r E D ∧ ∀ x, r x a → SubsetOf r x E) :
    PIdeal N D (traceIdeal N D c) where
  typed := fun a ma => (h.mem_powerSet _ _).2 ((mem_traceIdeal N).1 ma).1
  countable := fun _ ma => ((mem_traceIdeal N).1 ma).2.1
  finite := fun _ sub f => (mem_traceIdeal N).2 ⟨sub,f.countable N,fun _ _ _ _ => f.subset N (fun _ m => (h.mem_interSet.1 m).1)⟩
  lower := by
    intro a b ab mb
    obtain ⟨db,cb,fb⟩ := (mem_traceIdeal N).1 mb
    exact (mem_traceIdeal N).2 ⟨fun x mx => db x (ab x mx),(CardLE.of_subset ab).trans cb,fun E me n mn =>
      (fb E me n mn).subset N (fun x mx => h.mem_interSet.2 ⟨ab x (h.mem_interSet.1 mx).1,(h.mem_interSet.1 mx).2⟩)⟩
  union := by
    intro a ma b mb
    obtain ⟨da,ca,fa⟩ := (mem_traceIdeal N).1 ma
    obtain ⟨db,cb,fb⟩ := (mem_traceIdeal N).1 mb
    apply (mem_traceIdeal N).2
    refine ⟨fun x hx => (h.mem_unionPair.1 hx).elim (da x) (db x),CardLE.union_pair N N.ordinal (fun _ m => m) ca cb,?_⟩
    intro E me n mn
    apply ((fa E me n mn).union N (fb E me n mn)).subset N
    intro x mx
    obtain ⟨ab,row⟩ := h.mem_interSet.1 mx
    exact h.mem_unionPair.2 ((h.mem_unionPair.1 ab).elim (fun m => Or.inl (h.mem_interSet.2 ⟨m,row⟩)) (fun m => Or.inr (h.mem_interSet.2 ⟨m,row⟩)))
  diagonal := by
    intro f ff
    let a := h.value f
    let ca := (h.classMap_const f).apply h h.classMap_id
    have good {i : M} (mi : r i N.set) := (mem_traceIdeal N).1 (h.value_mem ff mi)
    let U := h.unionSet (h.classImage ca N.set)
    have count : CardLE h U N.set := CardLE.indexed_union N ca N.ordinal (fun _ m => m) (CardLE.of_subset (fun _ m => m))
      (fun _ mi => (good mi).2.1)
    have memU {x : M} : r x U ↔ ∃ i, r i N.set ∧ r x (a i) := by
      simp only [U,h.mem_unionSet,h.mem_classImage,exists_prop]
      aesop
    have subU : SubsetOf r U D := fun x m => by obtain ⟨i,mi,xi⟩ := memU.1 m; exact (good mi).1 x xi
    obtain ⟨E,me,ub⟩ := upper U subU count
    let B (j : M) := colorRow h D c j E
    let cb := colorRow_class (D:=D) (c:=c) h.classMap_id (h.classMap_const E)
    let cw := h.classMap_diffSet ca cb
    let b := h.unionSet (h.classImage cw N.set)
    have memb {x : M} : r x b ↔ ∃ i, r i N.set ∧ r x (a i) ∧ ¬r x (B i) := by
      refine (h.mem_unionSet _ _).trans ⟨?_,?_⟩
      · rintro ⟨s,hs,xs⟩
        obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cw _ _).1 hs
        exact ⟨i,mi,h.mem_diffSet.1 xs⟩
      · rintro ⟨i,mi,xi,neg⟩
        exact ⟨_,(h.mem_classImage cw _ _).2 ⟨i,mi,rfl⟩,h.mem_diffSet.2 ⟨xi,neg⟩⟩
    have bu : SubsetOf r b U := fun x m => by obtain ⟨i,mi,xi,_⟩ := memb.1 m; exact memU.2 ⟨i,mi,xi⟩
    refine ⟨b,(traceIdeal_at_bound N fc dir tri (fun x mx => subU x (bu x mx)) ((CardLE.of_subset bu).trans count) me
      (fun x mx => ub x (bu x mx))).2 ?_,?_⟩
    · intro n mn
      let cf := h.classMap_interSet ca (h.classMap_const (B n))
      apply (N.finite_indexed_union cf (fun _ mi => (good mi).2.2 E me n mn) mn).subset N
      intro x mx
      obtain ⟨inb,xr⟩ := h.mem_interSet.1 mx
      obtain ⟨j,mj,xj,bad⟩ := memb.1 inb
      have jn : r j n := by
        rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal mj) (Model.ordinal_mem N.ordinal mn) with lt|eq|gt
        · exact lt
        · exact (bad (eq ▸ xr)).elim
        · obtain ⟨md,xe,bb⟩ := mem_colorRow.1 xr
          exact (bad (mem_colorRow.2 ⟨md,xe,fun t mt => (Model.ordinal_mem N.ordinal mj).1 n gt t (bb t mt)⟩)).elim
      exact (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cf _ _).2 ⟨j,jn,rfl⟩,h.mem_interSet.2 ⟨xj,xr⟩⟩
    · intro j mj
      apply ((good mj).2.2 E me j mj).subset N
      intro x mx
      obtain ⟨xj,neg⟩ := h.mem_diffSet.1 mx
      exact h.mem_interSet.2 ⟨xj,Classical.byContradiction (fun no => neg (memb.2 ⟨j,mj,xj,no⟩))⟩

end
end Cotorsion.GBC.Wilson.DirectedSet
