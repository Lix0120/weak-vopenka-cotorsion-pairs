import WvpCpc.GBC.Axioms

namespace Cotorsion.GBC
universe u
variable {M : Type u} {k n : ℕ}
namespace Elementary

def neg (p : Elementary k n) := p.imp falsum
def conj (p q : Elementary k n) := (p.imp q.neg).neg
def disj (p q : Elementary k n) := p.neg.imp q
def iff (p q : Elementary k n) := (p.imp q).conj (q.imp p)
def ex (p : Elementary k (n+1)) := (all p.neg).neg

variable (r : M → M → Prop) (K : Fin k → Set M) (v : Fin n → M)
@[simp] theorem realize_neg (p : Elementary k n) : p.neg.realize r K v ↔ ¬ p.realize r K v := Iff.rfl
@[simp] theorem realize_conj (p q : Elementary k n) : (p.conj q).realize r K v ↔ p.realize r K v ∧ q.realize r K v := by
  change (¬ (p.realize r K v → ¬ q.realize r K v)) ↔ _
  tauto
@[simp] theorem realize_disj (p q : Elementary k n) : (p.disj q).realize r K v ↔ p.realize r K v ∨ q.realize r K v := by
  change (¬ p.realize r K v → q.realize r K v) ↔ _
  tauto
@[simp] theorem realize_iff (p q : Elementary k n) : (p.iff q).realize r K v ↔ (p.realize r K v ↔ q.realize r K v) :=
  (realize_conj _ _ _ _ _).trans ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun h => ⟨h.1,h.2⟩⟩
@[simp] theorem realize_ex (p : Elementary k (n+1)) : (ex p).realize r K v ↔ ∃ x : M,p.realize r K (Fin.cons x v) := by
  change (¬ ∀ x, ¬ p.realize r K (Fin.cons x v)) ↔ _
  push_neg
  rfl

def unordered (x y z : Fin n) : Elementary k n :=
  all ((mem 0 z.succ).iff ((eq 0 x.succ).disj (eq 0 y.succ)))
def ordered (x y z : Fin n) : Elementary k n :=
  ex (ex ((unordered x.succ.succ x.succ.succ 1).conj ((unordered x.succ.succ y.succ.succ 0).conj (unordered 1 0 z.succ.succ))))
def entry (f x y : Fin n) : Elementary k n := ex ((mem 0 f.succ).conj (ordered x.succ y.succ 0))
def relation (i : Fin k) (x y : Fin n) : Elementary k n := ex ((pred i 0).conj (ordered x.succ y.succ 0))
def transitive (s : Fin n) : Elementary k n :=
  all ((mem 0 s.succ).imp (all ((mem 0 1).imp (mem 0 s.succ.succ))))
def ordinal (s : Fin n) : Elementary k n := (transitive s).conj (all ((mem 0 s.succ).imp (transitive 0)))

@[simp] theorem realize_unordered (x y z : Fin n) : (unordered x y z).realize r K v ↔ PairSet r (v x) (v y) (v z) := by
  simp [unordered,PairSet,realize]
@[simp] theorem realize_ordered (x y z : Fin n) : (ordered x y z).realize r K v ↔ OrderedPair r (v x) (v y) (v z) := by
  simp [ordered,OrderedPair]
@[simp] theorem realize_entry (f x y : Fin n) : (entry f x y).realize r K v ↔ GraphEntry r (v f) (v x) (v y) := by
  simp [entry,GraphEntry,realize]
@[simp] theorem realize_relation (i : Fin k) (x y : Fin n) : (relation i x y).realize r K v ↔ Rel r (K i) (v x) (v y) := by
  simp [relation,Rel,realize,Set.mem_def]
@[simp] theorem realize_transitive (s : Fin n) : (transitive s).realize r K v ↔ TransitiveSet r (v s) := by
  simp [transitive,TransitiveSet,realize]
@[simp] theorem realize_ordinal (s : Fin n) : (ordinal s).realize r K v ↔ OrdinalIn r (v s) := by
  simp [ordinal,OrdinalIn,realize]

end Elementary

namespace Model
variable {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

def upair (x y : M) : M := (h.pairing x y).choose
@[simp] theorem mem_upair {x y t : M} : r t (h.upair x y) ↔ t = x ∨ t = y := (h.pairing x y).choose_spec t

def opair (x y : M) : M := h.upair (h.upair x x) (h.upair x y)

theorem is_opair (x y : M) : OrderedPair r x y (h.opair x y) :=
  ⟨_,_,(h.pairing x x).choose_spec,(h.pairing x y).choose_spec,(h.pairing _ _).choose_spec⟩

include h in
theorem ordered_iff {x y t : M} : OrderedPair r x y t ↔ t = h.opair x y := by
  constructor
  · rintro ⟨a,b,ha,hb,ht⟩
    have ea := h.extensional a (h.upair x x) (fun z => (ha z).trans h.mem_upair.symm)
    have eb := h.extensional b (h.upair x y) (fun z => (hb z).trans h.mem_upair.symm)
    subst a b
    exact h.extensional _ _ (fun z => (ht z).trans h.mem_upair.symm)
  · rintro rfl
    exact h.is_opair _ _

private theorem left_mem {x y t : M} (ht : r t (h.opair x y)) : r x t := by
  rcases h.mem_upair.1 ht with rfl | rfl <;> exact h.mem_upair.2 (Or.inl rfl)

private theorem coord_mem {x y t z : M} (ht : r t (h.opair x y)) (hz : r z t) : z = x ∨ z = y := by
  rcases h.mem_upair.1 ht with rfl | rfl
  · exact Or.inl (or_self_iff.1 (h.mem_upair.1 hz))
  · exact h.mem_upair.1 hz

theorem opair_inj {x y a b : M} (e : h.opair x y = h.opair a b) : x = a ∧ y = b := by
  have mem₁ : r (h.upair a a) (h.opair x y) := e ▸ h.mem_upair.2 (Or.inl rfl)
  obtain rfl : x = a := or_self_iff.1 (h.mem_upair.1 (h.left_mem mem₁))
  have ma : r (h.upair x y) (h.opair x b) := by rw [← e]; exact h.mem_upair.2 (Or.inr rfl)
  have mb : r (h.upair x b) (h.opair x y) := by rw [e]; exact h.mem_upair.2 (Or.inr rfl)
  have h₁ : y = x ∨ y = b := h.coord_mem ma (h.mem_upair.2 (Or.inr rfl))
  have h₂ : b = x ∨ b = y := h.coord_mem mb (h.mem_upair.2 (Or.inr rfl))
  exact ⟨rfl,h₁.elim (fun hy => h₂.elim (fun hb => hy.trans hb.symm) Eq.symm) id⟩

theorem graphEntry_iff {f x y : M} : GraphEntry r f x y ↔ r (h.opair x y) f := by
  simp [GraphEntry,h.ordered_iff]
theorem rel_iff (F : Set M) {x y : M} : Rel r F x y ↔ h.opair x y ∈ F := by
  simp [Rel,h.ordered_iff]

include h in
theorem separate {k n : ℕ} (p : Elementary k (n+1)) (K : Fin k → Set M) (hK : ∀ i,K i ∈ classes)
    (v : Fin n → M) (a : M) : ∃ b, ∀ x, r x b ↔ r x a ∧ p.realize r K (Fin.cons x v) :=
  h.separation _ (h.comprehension p K hK v) a

end
end Model
end Cotorsion.GBC
