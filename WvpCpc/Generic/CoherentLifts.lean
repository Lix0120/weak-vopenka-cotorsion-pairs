import WvpCpc.Generic.Approximation
import Mathlib.Order.Sublattice

namespace Cotorsion.PointedBasis.Translations
open Function Set
universe u v
noncomputable section
variable {D : Type u} [SemilatticeSup D] {P : PointedBasis.{u,v} D} (T : P.Translations)

/-- The minimum finite support errors are constant on an upper cone of the chain. -/
theorem coherent_lifts (N : Set D) (non : N.Nonempty)
    (supClosed : ∀ i ∈ N, ∀ j ∈ N, i ⊔ j ∈ N)
    (seq : ∀ f : ℕ → N, ∃ d : N, ∀ n, f n ≤ d)
    (A : D) (upper : ∀ i : N, i.val ≤ A)
    (K : ∀ i : N, Set (P.B i.val))
    (closed : ∀ i j : N, ∀ (h : i.val ≤ j.val) (v : P.Vec j.val), (∀ b ∈ v.support, b ∈ K j) →
      ∀ b ∈ (T.system.res h v : P.Vec i.val).support, b ∈ K i) :
    ∃ s : ∀ i : N, P.Vec i.val, (∀ i b, b ∈ (s i).support → b ∈ K i) ∧
      ∀ (i j : N) (h : i.val ≤ j.val), T.system.res h (s j) = s i := by
  classical
  letI : SemilatticeSup N := Subtype.semilatticeSup fun x y hx hy => supClosed x hx y hy
  let U : InverseSets N := {
    obj := fun i => P.Vec i.val
    res := fun {i j} h v => T.system.res (show i.val ≤ j.val from h) v
    res_self := fun i v => T.system.res_self i.val v
    res_comp := fun h g v => T.system.res_comp h g v }
  let r {i j : D} (h : i ≤ j) (v : P.Vec j) : P.Vec i := P.push h v + T.shift h
  let y (i : N) : P.Vec i.val := T.system.res (upper i) (0 : P.Vec A)
  have yeq {i j : N} (h : i.val ≤ j.val) : r h (y j) = y i := T.system.res_comp h (upper j) _
  let x (i : N) := projection (K i) (y i)
  let size (i : N) := (y i - x i).support.card
  have xs (i : N) := projection_supported (K i) (y i)
  have bounds {i j : N} (h : i.val ≤ j.val) :
      size i ≤ (y i - r h (x j)).support.card ∧ (y i - r h (x j)).support.card ≤ size j := by
    constructor
    · exact Finset.card_le_card (error_subset (K i) (y i) (closed i j h (x j) (xs j)))
    · have e : y i - r h (x j) = P.push h (y j - x j) := by
        rw [← yeq h]
        change P.push h (y j) + T.shift h - (P.push h (x j) + T.shift h) = _
        rw [add_sub_add_right_eq_sub,map_sub]
      rw [e]
      exact P.support_push_le h _
  have large : ∃ a : N, ∀ i, size i ≤ size a := by
    let f (n : ℕ) : N := if e : ∃ i, size i = n then e.choose else ⟨non.choose,non.choose_spec⟩
    obtain ⟨a,ha⟩ := seq f
    refine ⟨a,fun i => ?_⟩
    have he : ∃ j, size j = size i := ⟨i,rfl⟩
    have eqn : size (f (size i)) = size i := by simpa only [f,dif_pos he] using he.choose_spec
    exact eqn ▸ ((bounds (ha (size i))).1.trans (bounds (ha (size i))).2)
  obtain ⟨a,ha⟩ := large
  have cof : IsCofinal (Ici a) := fun i => ⟨i ⊔ a,show a ≤ i ⊔ a from le_sup_right,le_sup_left⟩
  have compat (i : N) (hi : i ∈ Ici a) (j : N) (_ : j ∈ Ici a) (h : i ≤ j) :
      U.res h (x j) = x i := by
    apply unique_minimum (K i) (y i) (closed i j h _ (xs j))
    exact (bounds h).2.trans ((ha j).trans ((bounds hi).1.trans (bounds hi).2))
  let s := U.extend cof (fun i _ => x i) compat
  refine ⟨s.val,fun i b hb => ?_,fun i j h => s.prop i j h⟩
  let j := i ⊔ a
  have hj : j ∈ Ici a := show a ≤ j from le_sup_right
  have eve : s.val j = x j := U.extend_eq cof _ compat _ hj
  have eqn : T.system.res (show i.val ≤ j.val from (show i ≤ j from le_sup_left)) (x j) = s.val i := by
    rw [← eve]; exact s.prop i j le_sup_left
  exact closed i j le_sup_left _ (xs j) b (eqn.symm ▸ hb)

end
end Cotorsion.PointedBasis.Translations
