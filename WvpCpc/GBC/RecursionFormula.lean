import WvpCpc.GBC.Elementary

namespace Cotorsion.GBC
universe u
variable {M : Type u}

/-- The first coordinate of p is in a. -/
def InDomain (r : M → M → Prop) (a p : M) : Prop := ∃ i, r i a ∧ ∃ y, OrderedPair r i y p

/-- The restriction of a set graph s to i is t. -/
def Restricts (r : M → M → Prop) (s i t : M) : Prop := ∀ p, r p t ↔ r p s ∧ InDomain r i p

def History (r : M → M → Prop) (F : Set M) (a s : M) : Prop :=
  (∀ p, r p s → InDomain r a p) ∧ (∀ i, r i a → ∃! y, GraphEntry r s i y) ∧
  ∀ i, r i a → ∀ y, GraphEntry r s i y → ∃ t, Restricts r s i t ∧ Rel r F t y

def RecValue (r : M → M → Prop) (F : Set M) (i y : M) : Prop := ∃ t, History r F i t ∧ Rel r F t y

namespace Elementary
variable {k n : ℕ} (r : M → M → Prop) (K : Fin k → Set M) (v : Fin n → M)

def inDomain (a p : Fin n) : Elementary k n :=
  ex ((mem 0 a.succ).conj (ex (ordered 1 0 p.succ.succ)))
def restricts (s i t : Fin n) : Elementary k n :=
  all ((mem 0 t.succ).iff ((mem 0 s.succ).conj (inDomain i.succ 0)))
def uniqueEntry (s i : Fin n) : Elementary k n :=
  ex ((entry s.succ i.succ 0).conj (all ((entry s.succ.succ i.succ.succ 0).imp (eq 0 1))))
def history (F : Fin k) (a s : Fin n) : Elementary k n :=
  (all ((mem 0 s.succ).imp (inDomain a.succ 0))).conj
    ((all ((mem 0 a.succ).imp (uniqueEntry s.succ 0))).conj
      (all ((mem 0 a.succ).imp (all ((entry s.succ.succ 1 0).imp
        (ex ((restricts s.succ.succ.succ (Fin.succ (Fin.succ 0)) 0).conj (relation F 0 1))))))))
def recValue (F : Fin k) (i y : Fin n) : Elementary k n := ex ((history F i.succ 0).conj (relation F 0 y.succ))
def recGraph (F : Fin k) (z : Fin n) : Elementary k n :=
  ex (ex ((ordered 1 0 z.succ.succ).conj ((ordinal 1).conj (recValue F 1 0))))
def recPair (F : Fin k) (z : Fin n) : Elementary k n :=
  ex (ex (ex ((ordered (Fin.succ (Fin.succ 0)) 0 z.succ.succ.succ).conj ((ordered (Fin.succ (Fin.succ 0)) 1 0).conj (recValue F (Fin.succ (Fin.succ 0)) 1)))))
def disagree (s t i : Fin n) : Elementary k n :=
  ex (ex ((entry s.succ.succ i.succ.succ 1).conj ((entry t.succ.succ i.succ.succ 0).conj (eq 1 0).neg)))

@[simp] theorem realize_inDomain (a p : Fin n) : (inDomain a p).realize r K v ↔ InDomain r (v a) (v p) := by
  simp [inDomain,InDomain,realize]
@[simp] theorem realize_restricts (s i t : Fin n) : (restricts s i t).realize r K v ↔ Restricts r (v s) (v i) (v t) := by
  simp [restricts,Restricts,realize]
@[simp] theorem realize_uniqueEntry (s i : Fin n) : (uniqueEntry s i).realize r K v ↔ ∃! y, GraphEntry r (v s) (v i) y := by
  simp [uniqueEntry,ExistsUnique,realize]
@[simp] theorem realize_history (F : Fin k) (a s : Fin n) : (history F a s).realize r K v ↔ History r (K F) (v a) (v s) := by
  simp [history,History,realize]
  intros
  rfl
@[simp] theorem realize_recValue (F : Fin k) (i y : Fin n) : (recValue F i y).realize r K v ↔ RecValue r (K F) (v i) (v y) := by
  simp [recValue,RecValue]
@[simp] theorem realize_recGraph (F : Fin k) (z : Fin n) : (recGraph F z).realize r K v ↔
    ∃ i y, OrderedPair r i y (v z) ∧ OrdinalIn r i ∧ RecValue r (K F) i y := by
  simp [recGraph]
@[simp] theorem realize_recPair (F : Fin k) (z : Fin n) : (recPair F z).realize r K v ↔
    ∃ i y p, OrderedPair r i p (v z) ∧ OrderedPair r i y p ∧ RecValue r (K F) i y := by
  simp [recPair]
  rfl
@[simp] theorem realize_disagree (s t i : Fin n) : (disagree s t i).realize r K v ↔
    ∃ x y, GraphEntry r (v s) (v i) x ∧ GraphEntry r (v t) (v i) y ∧ x ≠ y := by
  simp [disagree,realize]

end Elementary
end Cotorsion.GBC
