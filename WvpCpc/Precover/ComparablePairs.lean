import WvpCpc.Precover.Subadditive

namespace Cotorsion
open Set
universe u
variable (D : Type u) [PartialOrder D]

abbrev ComparablePairs := {p : D × D // p.1 < p.2}

def Subadditive (c : ComparablePairs D → ℕ) : Prop :=
  ∀ ⦃x y z : D⦄ (h : x < y) (h' : y < z),
    c ⟨(x,z),h.trans h'⟩ ≤ max (c ⟨(x,y),h⟩) (c ⟨(y,z),h'⟩) ∧
    c ⟨(x,y),h⟩ ≤ max (c ⟨(x,z),h.trans h'⟩) (c ⟨(y,z),h'⟩)

def StronglyUnbounded (c : ComparablePairs D → ℕ) : Prop :=
  ∀ H : Set D, IsCofinal H → ∀ m : ℕ, ∃ (x : D) (_ : x ∈ H) (y : D) (_ : y ∈ H) (h : x < y),
    m < c ⟨(x,y),h⟩

/-- A coloring on strict pairs extends by zero at equal endpoints. -/
theorem boundedSubadditive_iff :
    BoundedSubadditive D ↔ ¬ ∃ c : ComparablePairs D → ℕ, Subadditive D c ∧ StronglyUnbounded D c := by
  classical
  constructor
  · rintro hb ⟨c,hs,hu⟩
    let f (x y : D) := if h : x < y then c ⟨(x,y),h⟩ else 0
    have hd (x : D) : f x x = 0 := by simp [f]
    have ht {x y z : D} (h : x ≤ y) (h' : y ≤ z) :
        f x z ≤ max (f x y) (f y z) ∧ f x y ≤ max (f x z) (f y z) := by
      rcases h.eq_or_lt with rfl|h
      · simp [hd]
      rcases h'.eq_or_lt with rfl|h'
      · simp [hd]
      simpa [f,h,h',h.trans h'] using hs h h'
    obtain ⟨H,hH,m,hm⟩ := hb f hd ht
    obtain ⟨x,hx,y,hy,h,hc⟩ := hu H hH m
    exact (not_lt_of_ge (hm x hx y hy h.le)) (by simpa [f,h] using hc)
  · intro hn c hc hs
    let f : ComparablePairs D → ℕ := fun p => c p.val.1 p.val.2
    have hf : Subadditive D f := fun _ _ _ h h' => hs h.le h'.le
    have hu : ¬ StronglyUnbounded D f := fun h => hn ⟨f,hf,h⟩
    unfold StronglyUnbounded at hu
    push_neg at hu
    obtain ⟨H,hH,m,hm⟩ := hu
    refine ⟨H,hH,m,fun x hx y hy h => ?_⟩
    rcases h.eq_or_lt with rfl|h
    · simp [hc]
    · exact hm x hx y hy h

end Cotorsion
