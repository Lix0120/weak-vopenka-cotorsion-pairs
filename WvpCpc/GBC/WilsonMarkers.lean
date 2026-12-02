import Mathlib.Order.WellFounded
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Push

namespace Cotorsion.GBC.Wilson

universe u v
variable {n : ℕ} {X : Type u} {Y : Type v}

/-- A graph with finitely many vertex colors and three incidence levels. -/
structure Colored (n : ℕ) (X : Type u) where
  edge : X → X → Prop
  color : X → Fin n
  level : X → Fin 3
  increasing : ∀ {x y}, edge x y → level x < level y

abbrev Marker (n : ℕ) := Fin (n+6)
abbrev Vertex (n : ℕ) (X : Type u) := Marker n ⊕ X

def label (c : Fin n) : Marker n := ⟨c.val+1,by omega⟩

/-- The oriented clique of markers and its incidence with the colored data vertices. -/
def Edge (A : Colored n X) : Vertex n X → Vertex n X → Prop
  | .inl i, .inl j => i < j
  | .inr x, .inr y => A.edge x y
  | .inr _, .inl i => i = 0
  | .inl i, .inr y => i = label (A.color y)

@[simp] theorem label_ne_zero (c : Fin n) : label c ≠ 0 := fun e => Nat.succ_ne_zero _ (congrArg Fin.val e)

private theorem either_mark (B : Colored n Y) (d : Y) {w : Marker n}
    (e : Edge B (.inl w) (.inr d) ∨ Edge B (.inr d) (.inl w)) :
    w = 0 ∨ w = label (B.color d) := e.symm

private def bucket (B : Colored n Y) : Vertex n Y → Fin 5
  | .inl k => if k = 0 then 0 else 1
  | .inr y => ⟨(B.level y).val+2,by have := (B.level y).isLt; omega⟩

private theorem different_buckets (B : Colored n Y) (d : Y)
    {a b : Vertex n Y} (ab : Edge B a b)
    (on : ∀ k, a = .inl k ∨ b = .inl k → k = 0 ∨ k = label (B.color d)) :
    bucket B a ≠ bucket B b := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change i < j at ab
      obtain hi | hi := on i (Or.inl rfl) <;> obtain hj | hj := on j (Or.inr rfl)
      all_goals subst i; subst j
      all_goals first | exact (lt_irrefl _ ab).elim | simp [bucket]
    | inr y =>
      intro e
      have := congrArg Fin.val e
      by_cases hi : i = 0 <;> simp [bucket,hi] at this
  | inr x =>
    cases b with
    | inl j =>
      intro e
      have := congrArg Fin.val e
      by_cases hj : j = 0 <;> simp [bucket,hj] at this
    | inr y =>
      intro e
      have eq := congrArg Fin.val e
      change (B.level x).val+2 = (B.level y).val+2 at eq
      have lt : (B.level x).val < (B.level y).val := B.increasing ab
      omega

private theorem markers (A : Colored n X) (B : Colored n Y) (f : Vertex n X → Vertex n Y)
    (hom : ∀ {a b}, Edge A a b → Edge B (f a) (f b)) (j : Marker n) : ∃ k : Marker n, f (.inl j) = .inl k := by
  cases eq : f (.inl j) with
  | inl k => exact ⟨k,rfl⟩
  | inr d =>
    have on (i k : Marker n) (e : f (.inl i) = .inl k) : k = 0 ∨ k = label (B.color d) := by
      rcases lt_trichotomy i j with ij | ij | ji
      · exact either_mark B d (Or.inl (e ▸ eq ▸ hom (show Edge A (.inl i) (.inl j) from ij)))
      · subst i; exact (Sum.noConfusion (e.symm.trans eq))
      · exact either_mark B d (Or.inr (eq ▸ e ▸ hom (show Edge A (.inl j) (.inl i) from ji)))
    let g (i : Marker n) := bucket B (f (.inl i))
    have ne {i k : Marker n} (ik : i < k) : g i ≠ g k :=
      different_buckets B d (hom (show Edge A (.inl i) (.inl k) from ik))
        (fun t e => e.elim (on i t) (on k t))
    have inj : Function.Injective g := fun {i k} e => (lt_trichotomy i k).elim
      (fun lt => (ne lt e).elim) (fun t => t.elim id (fun lt => (ne lt e.symm).elim))
    have small := Fintype.card_le_of_injective g inj
    simp only [Marker,Fintype.card_fin] at small
    omega

/-- Every graph homomorphism fixes the marker clique pointwise. -/
theorem fixes_markers (A : Colored n X) (B : Colored n Y) (f : Vertex n X → Vertex n Y)
    (hom : ∀ {a b}, Edge A a b → Edge B (f a) (f b)) (i : Marker n) : f (.inl i) = .inl i := by
  choose k hk using markers A B f hom
  have inc : StrictMono k := fun a b ab => by
    have E := hom (show Edge A (.inl a) (.inl b) from ab)
    rw [hk,hk] at E
    exact E
  let e := Equiv.ofBijective k ⟨inc.injective,Finite.surjective_of_injective inc.injective⟩
  have inv : StrictMono e.symm := fun a b hab => by
    apply inc.lt_iff_lt.1
    change e (e.symm a) < e (e.symm b)
    simpa only [e.apply_symm_apply] using hab
  have ki : k i = i := le_antisymm (show e i ≤ i from (inv.id_le (e i)).trans_eq (e.symm_apply_apply i)) (inc.id_le i)
  exact (hk i).trans (congrArg Sum.inl ki)

/-- Restriction to data vertices and extension by the fixed markers give the same homomorphisms. -/
theorem restrict_hom (A : Colored n X) (B : Colored n Y) (f : Vertex n X → Vertex n Y)
    (hom : ∀ {a b}, Edge A a b → Edge B (f a) (f b)) :
    ∃ g : X → Y, (∀ x, f (.inr x) = .inr (g x)) ∧
      (∀ x, B.color (g x) = A.color x) ∧ ∀ ⦃x y⦄, A.edge x y → B.edge (g x) (g y) := by
  have fix := fixes_markers A B f hom
  have data (x : X) : ∃ y : Y, f (.inr x) = .inr y := by
    cases e : f (.inr x) with
    | inr y => exact ⟨y,rfl⟩
    | inl i =>
      have base := hom (show Edge A (.inr x) (.inl 0) from rfl)
      rw [fix,e] at base
      exact (not_lt_of_ge (Fin.zero_le i) (show i < 0 from base)).elim
  choose g hg using data
  refine ⟨g,hg,fun x => ?_,fun x y xy => ?_⟩
  · have H := hom (show Edge A (.inl (label (A.color x))) (.inr x) from rfl)
    rw [fix,hg] at H
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (show label (A.color x) = label (B.color (g x)) from H)).symm)
  · have arr := hom (show Edge A (.inr x) (.inr y) from xy)
    rw [hg,hg] at arr
    exact arr

theorem extend_hom (A : Colored n X) (B : Colored n Y) (g : X → Y) (colors : ∀ x, B.color (g x) = A.color x)
    (pres : ∀ ⦃x y⦄, A.edge x y → B.edge (g x) (g y)) {a b : Vertex n X} (ab : Edge A a b) :
    Edge B (Sum.map id g a) (Sum.map id g b) := by
  cases a <;> cases b
  · exact ab
  · rename_i i y; change i = label (B.color (g y)); rw [colors]; exact ab
  · exact ab
  · exact pres ab

end Cotorsion.GBC.Wilson
