import WvpCpc.GBC.PIDSubsetNames
import Mathlib.Data.Countable.Defs

namespace Cotorsion.GBC.ForcingOrder

universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
variable {h : Model r classes} (P : ForcingOrder h)

/-- Every condition in an externally countable ground model is in a generic filter. -/
theorem exists_generic_of_countable [Countable M] {p : M} (mp : r p P.carrier) :
    ∃ G : Set M, p ∈ G ∧ P.Generic G := by
  classical
  letI : Nonempty M := ⟨p⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat M
  let Dense (D : M) := SubsetOf r D P.carrier ∧
    ∀ q, r q P.carrier → ∃ s, r s D ∧ P.Le s q
  let Q := {q : M // r q P.carrier}
  have refine (n : ℕ) (q : Q) : ∃ s : Q, P.Le s.1 q.1 ∧ (Dense (e n) → r s.1 (e n)) := by
    by_cases d : Dense (e n)
    · obtain ⟨s, ms, sq⟩ := d.2 q q.2
      exact ⟨⟨s, d.1 s ms⟩, sq, fun _ => ms⟩
    · exact ⟨q, P.refl q q.2, fun hd => (d hd).elim⟩
  let seq : ℕ → Q := Nat.rec ⟨p, mp⟩ (fun n q => (refine n q).choose)
  have step (n : ℕ) : P.Le (seq (n+1)).1 (seq n).1 ∧
      (Dense (e n) → r (seq (n+1)).1 (e n)) := (refine n (seq n)).choose_spec
  have desc {i j : ℕ} (ij : i ≤ j) : P.Le (seq j).1 (seq i).1 := by
    induction ij with
    | refl => exact P.refl _ (seq i).2
    | @step j _ ih => exact P.trans _ (seq (j+1)).2 _ (seq j).2 _ (seq i).2 (step j).1 ih
  let G : Set M := {q | r q P.carrier ∧ ∃ n, P.Le (seq n).1 q}
  have mem (n : ℕ) : (seq n).1 ∈ G := ⟨(seq n).2, n, P.refl _ (seq n).2⟩
  refine ⟨G, mem 0, fun {_} m => m.1, ⟨p, mem 0⟩, ?_, ?_, ?_⟩
  · rintro a b ⟨ma, n, na⟩ mb ab
    exact ⟨mb, n, P.trans _ (seq n).2 a ma b mb na ab⟩
  · rintro a b ⟨ma, i, ia⟩ ⟨mb, j, jb⟩
    let k := max i j
    exact ⟨(seq k).1, mem k, P.trans _ (seq k).2 _ (seq i).2 a ma (desc (le_max_left i j)) ia,
      P.trans _ (seq k).2 _ (seq j).2 b mb (desc (le_max_right i j)) jb⟩
  · intro D typed dense
    obtain ⟨n, rfl⟩ := onto D
    exact ⟨_, mem (n+1), (step n).2 ⟨typed, dense⟩⟩

end Cotorsion.GBC.ForcingOrder
