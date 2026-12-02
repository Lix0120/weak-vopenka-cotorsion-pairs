import WvpCpc.Tower

namespace Cotorsion.InverseSystem

open Order

universe u v w

variable {S : Type w} [Ring S] {δ : Ordinal.{u}} {A : Set.Iic δ → Type v}
  [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)] (a : InverseSystem S A)

private theorem surjective_toLimit
    (hlim : ∀ l : Set.Iic δ, IsSuccLimit l.1 → Function.Bijective (a.toLimit l))
    (hsucc : ∀ (t : Set.Iic δ) (h : t.1 < δ),
      Function.Surjective (a.map (α := t) (β := nextStage t h) (le_succ t.1)))
    (t : Set.Iic δ) (ht : ¬ IsMin t.1) : Function.Surjective (a.toLimit t) := by
  rcases t with ⟨τ, hτ⟩
  rcases isMin_or_mem_range_succ_or_isSuccLimit τ with hm | ⟨σ, rfl⟩ | hl
  · exact (ht hm).elim
  · intro z
    have hσ : σ < δ := (lt_succ σ).trans_le hτ
    let s : Set.Iic δ := ⟨σ, hσ.le⟩
    let j : Set.Iio (nextStage s hσ) := ⟨s, lt_succ σ⟩
    obtain ⟨y, hy⟩ := hsucc s hσ (z.1 j)
    refine ⟨y, Subtype.ext (funext fun k => ?_)⟩
    have hk : k.1 ≤ s := (lt_succ_iff (α := Ordinal)).mp (show k.1.1 < succ σ from k.2)
    calc
      a.map k.2.le y = a.map hk (a.map (α := s) (β := nextStage s hσ) (le_succ σ) y) :=
        (DFunLike.congr_fun (a.map_comp hk (le_succ σ : s ≤ nextStage s hσ)) y).symm
      _ = a.map hk (z.1 j) := by rw [hy]
      _ = z.1 k := z.2 k j hk
  · exact (hlim _ hl).2

/-- Surjectivity for a continuous ordinal tower with surjective successor maps. -/
theorem surjective
    (hlim : ∀ l : Set.Iic δ, IsSuccLimit l.1 → Function.Bijective (a.toLimit l))
    (hsucc : ∀ (t : Set.Iic δ) (h : t.1 < δ),
      Function.Surjective (a.map (α := t) (β := nextStage t h) (le_succ t.1)))
    {α β : Set.Iic δ} (h : α ≤ β) : Function.Surjective (a.map h) := by
  classical
  intro x
  -- At and below α, the values are the restrictions of x. Above α, choose a lift of the earlier family.
  let step (t : Set.Iic δ) (v : ∀ j : Set.Iic δ, j < t → A j) : A t :=
    if ht : t ≤ α then a.map ht x
    else Classical.epsilon (fun y : A t => ∀ (j : Set.Iic δ) (hj : j < t),
      a.map hj.le y = v j hj)
  let v : (t : Set.Iic δ) → A t := wellFounded_lt.fix step
  have eqn (t : Set.Iic δ) : v t = step t (fun j _ => v j) := WellFounded.fix_eq _ _ _
  have below (t : Set.Iic δ) (ht : t ≤ α) : v t = a.map ht x := by
    rw [eqn t]
    simp only [step, dif_pos ht]
  have compat (t : Set.Iic δ) : ∀ (j : Set.Iic δ) (hj : j ≤ t), a.map hj (v t) = v j := by
    refine (wellFounded_lt (α := Set.Iic δ)).induction
      (C := fun k => ∀ (j : Set.Iic δ) (hj : j ≤ k), a.map hj (v k) = v j) t ?_
    intro t ih
    intro j hj
    rcases lt_or_eq_of_le hj with hj' | rfl
    · by_cases ht : t ≤ α
      · rw [below t ht, below j (hj.trans ht)]
        exact DFunLike.congr_fun (a.map_comp hj ht) x
      · let z : a.limit t := ⟨fun k => v k.1, fun k l hkl => ih l.1 l.2 k.1 hkl⟩
        have hpos : ¬ IsMin t.1 := not_isMin_of_lt (show α.1 < t.1 from lt_of_not_ge ht)
        obtain ⟨y, hy⟩ := a.surjective_toLimit hlim hsucc t hpos z
        have hex : ∃ y : A t, ∀ (k : Set.Iic δ) (hk : k < t), a.map hk.le y = v k := by
          refine ⟨y, fun k hk => ?_⟩
          exact congrArg (fun z : a.limit t => z.1 ⟨k, hk⟩) hy
        conv_lhs => rw [eqn t]; simp only [step, dif_neg ht]
        exact Classical.epsilon_spec hex j hj'
    · rw [a.map_self]
      rfl
  exact ⟨v β, (compat β α h).trans ((below α le_rfl).trans
    (DFunLike.congr_fun (a.map_self α) x))⟩

#print axioms surjective

end Cotorsion.InverseSystem
