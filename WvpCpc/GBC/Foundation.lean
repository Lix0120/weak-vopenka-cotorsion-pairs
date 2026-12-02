import WvpCpc.GBC.InternalOrdinals

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

def InductiveSet (r : M → M → Prop) (s : M) : Prop :=
  (∃ e, (∀ z, ¬ r z e) ∧ r e s) ∧ ∀ x, r x s → ∃ t, r t s ∧ ∀ z, r z t ↔ z = x ∨ r z x

namespace Elementary
variable {k n : ℕ} (r : M → M → Prop) (K : Fin k → Set M) (v : Fin n → M)
def successorOf (x y : Fin n) : Elementary k n := all ((mem 0 y.succ).iff ((eq 0 x.succ).disj (mem 0 x.succ)))
def inductiveSet (s : Fin n) : Elementary k n :=
  (ex ((all (mem 0 1).neg).conj (mem 0 s.succ))).conj
    (all ((mem 0 s.succ).imp (ex ((mem 0 s.succ.succ).conj (successorOf 1 0)))))
@[simp] theorem realize_successorOf (x y : Fin n) : (successorOf x y).realize r K v ↔ ∀ z,r z (v y) ↔ z = v x ∨ r z (v x) := by simp [successorOf,realize]
@[simp] theorem realize_inductiveSet (s : Fin n) : (inductiveSet s).realize r K v ↔ InductiveSet r (v s) := by simp [inductiveSet,InductiveSet,realize]

def unionIter : ℕ → {n : ℕ} → Fin n → Fin n → Elementary k n
  | 0,_,x,s => mem x s
  | d+1,_,x,s => ex ((mem x.succ 0).conj (unionIter d 0 s.succ))
end Elementary

namespace Model
variable (h : Model r classes)
noncomputable section

theorem inductive_iff {s : M} : InductiveSet r s ↔ r h.emptySet s ∧ ∀ x, r x s → r (h.successor x) s := by
  constructor
  · rintro ⟨⟨e,hn,he⟩,hs⟩
    have ee := h.extensional e h.emptySet (fun z => ⟨fun hz => (hn z hz).elim,fun hz => (h.not_mem_empty z hz).elim⟩)
    refine ⟨ee ▸ he,fun x hx => ?_⟩
    obtain ⟨t,ht,hsucc⟩ := hs x hx
    exact h.extensional t (h.successor x) (fun z => (hsucc z).trans (h.mem_successor x z).symm) ▸ ht
  · exact fun ⟨he,hs⟩ => ⟨⟨_,h.not_mem_empty,he⟩,fun x hx => ⟨_,hs x hx,h.mem_successor x⟩⟩

include h in
theorem infinite_ordinal : ∃ n, OrdinalIn r n ∧ InductiveSet r n := by
  obtain ⟨w,e,hn,he,hstep⟩ := h.infinity
  have wi := h.inductive_iff.1 (show InductiveSet r w from ⟨⟨e,hn,he⟩,hstep⟩)
  let φ : Elementary 0 1 := Elementary.all ((Elementary.inductiveSet 0).imp (Elementary.mem 1 0))
  obtain ⟨n,hN⟩ := h.separate φ Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0 w
  have hN' (x : M) : r x n ↔ r x w ∧ ∀ t, InductiveSet r t → r x t := by simpa [φ,Elementary.realize] using hN x
  have ni : InductiveSet r n := h.inductive_iff.2 ⟨(hN' _).2 ⟨wi.1,fun t ht => (h.inductive_iff.1 ht).1⟩,
    fun x hx => (hN' _).2 ⟨wi.2 _ ((hN' _).1 hx).1,fun t ht => (h.inductive_iff.1 ht).2 x (((hN' _).1 hx).2 t ht)⟩⟩
  have ni' := h.inductive_iff.1 ni
  obtain ⟨d,hd⟩ := h.separate (Elementary.ordinal (k:=0) (0 : Fin 1)) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0 n
  have hd' (x : M) : r x d ↔ r x n ∧ OrdinalIn r x := by simpa using hd x
  have di : InductiveSet r d := h.inductive_iff.2 ⟨(hd' _).2 ⟨ni'.1,h.empty_ordinal⟩, fun x hx =>
    (hd' _).2 ⟨ni'.2 _ ((hd' _).1 hx).1,h.successor_ordinal ((hd' _).1 hx).2⟩⟩
  obtain ⟨t,ht⟩ := h.separate (Elementary.subsetOf (k:=0) (0 : Fin 2) 1) Fin.elim0 (fun i => Fin.elim0 i) ![n] n
  have ht' (x : M) : r x t ↔ r x n ∧ SubsetOf r x n := by simpa using ht x
  have ti : InductiveSet r t := h.inductive_iff.2 ⟨(ht' _).2 ⟨ni'.1,fun z hz => (h.not_mem_empty z hz).elim⟩,
    fun x hx => (ht' _).2 ⟨ni'.2 _ ((ht' _).1 hx).1,fun z hz => ((h.mem_successor _ _).1 hz).elim
      (fun e => e ▸ ((ht' _).1 hx).1) (((ht' _).1 hx).2 z)⟩⟩
  exact ⟨n,⟨fun x hx => ((ht' _).1 (((hN' _).1 hx).2 t ti)).2,fun x hx => ((hd' _).1 (((hN' _).1 hx).2 d di)).2.1⟩,ni⟩

def unionIter : ℕ → M → M
  | 0,s => s
  | d+1,s => h.unionSet (unionIter d s)

theorem unionIter_formula {n k : ℕ} (K : Fin k → Set M) (v : Fin n → M) (d : ℕ) (x s : Fin n) :
    (Elementary.unionIter d x s).realize r K v ↔ r (v x) (h.unionIter d (v s)) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [Elementary.unionIter,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize,Fin.cons_succ,Fin.cons_zero,
      ih,unionIter,h.mem_unionSet]
    exact exists_congr (fun _ => and_comm)

private theorem coverStep_class (a : M) : ∃ F ∈ classes, ∀ s t, Rel r F s t ↔ t = h.insertSet a (h.unionIter 4 s) := by
  let φ : Elementary 0 2 := Elementary.ex (Elementary.ex ((Elementary.ordered 1 0 (Fin.succ (Fin.succ 0))).conj
    (Elementary.all ((Elementary.mem 0 1).iff ((Elementary.eq 0 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))).disj
      (Elementary.unionIter 4 0 (Fin.succ (Fin.succ 0))))))))
  let F := φ.classOf r Fin.elim0 ![a]
  refine ⟨F,h.comprehension _ _ (fun i => Fin.elim0 i) _,fun s t => ?_⟩
  rw [h.rel_iff]
  change φ.realize r Fin.elim0 (Fin.cons (h.opair s t) ![a]) ↔ _
  simp only [φ,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_ordered,Elementary.realize,
    Elementary.realize_iff,Elementary.realize_disj,h.unionIter_formula,Fin.cons_succ,Fin.cons_zero,Matrix.cons_val_zero,h.ordered_iff]
  constructor
  · rintro ⟨i,y,e,he⟩
    obtain ⟨rfl,rfl⟩ := h.opair_inj e
    exact h.extensional _ _ (fun z => (he z).trans (h.mem_insertSet _ _ _).symm)
  · rintro rfl
    exact ⟨s,_,rfl,h.mem_insertSet _ _⟩

include h in
theorem transitive_cover (a : M) : ∃ T, r a T ∧ TransitiveSet r T := by
  obtain ⟨n,hno,hni⟩ := h.infinite_ordinal
  obtain ⟨F,hF,hstep⟩ := h.coverStep_class a
  obtain ⟨G,hG,_,HG⟩ := h.classRecursion hF (fun s => ⟨_,(hstep _ _).2 rfl,fun _ ht => (hstep _ _).1 ht⟩)
  obtain ⟨b,hb⟩ := h.replacement G hG n (fun x hx => (HG _ (ordinal_mem hno hx)).1)
  refine ⟨h.unionSet b,?_,?_⟩
  · obtain ⟨v,hv,_⟩ := (HG h.emptySet h.empty_ordinal).1
    obtain ⟨s,_,hs⟩ := (HG h.emptySet h.empty_ordinal).2
    exact (h.mem_unionSet _ _).2 ⟨v,(hb v).2 ⟨_,(h.inductive_iff.1 hni).1,hv⟩, (hstep _ _).1 ((hs v).1 hv) ▸ (h.mem_insertSet _ _ _).2 (Or.inl rfl)⟩
  · intro x hx y hy
    obtain ⟨v,hvb,hxv⟩ := (h.mem_unionSet _ _).1 hx
    obtain ⟨i,hi,hiv⟩ := (hb v).1 hvb
    have si := h.successor_ordinal (ordinal_mem hno hi)
    obtain ⟨w,hw,_⟩ := (HG _ si).1
    obtain ⟨s,hs,he⟩ := (HG _ si).2
    have hm : r (h.opair i v) s := (hs _).2 ⟨(h.rel_iff G).1 hiv,h.inDomain_opair.2 ((h.mem_successor _ _).2 (Or.inl rfl))⟩
    have hw' := (hstep s w).1 ((he w).1 hw)
    refine (h.mem_unionSet _ _).2 ⟨w,(hb _).2 ⟨_,(h.inductive_iff.1 hni).2 _ hi,hw⟩,hw' ▸ (h.mem_insertSet _ _ _).2 (Or.inr ?_)⟩
    exact (h.mem_unionSet _ _).2 ⟨x,(h.mem_unionSet _ _).2 ⟨v,(h.mem_unionSet _ _).2
      ⟨h.upair i v,(h.mem_unionSet _ _).2 ⟨_,hm,h.mem_upair.2 (Or.inr rfl)⟩,h.mem_upair.2 (Or.inr rfl)⟩,hxv⟩,hy⟩

include h in
theorem class_foundation {C : Set M} (hc : C ∈ classes) (ne : ∃ a, a ∈ C) : ∃ x ∈ C, ∀ y, r y x → y ∉ C := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨T,hat,ht⟩ := h.transitive_cover a
  obtain ⟨b,hb⟩ := h.separation C hc T
  obtain ⟨x,hx,hm⟩ := h.foundation b ⟨a,(hb a).2 ⟨hat,ha⟩⟩
  exact ⟨x,((hb x).1 hx).2,fun y hy hyc => hm _ hy ((hb y).2 ⟨ht _ ((hb x).1 hx).1 _ hy,hyc⟩)⟩

end
end Model
end Cotorsion.GBC
