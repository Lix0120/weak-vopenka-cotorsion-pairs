import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold

namespace Cotorsion
open Set Function
universe u v w

/-- Every subadditive coloring of comparable pairs is bounded on a cofinal subset. -/
def BoundedSubadditive (D : Type u) [Preorder D] : Prop :=
  ∀ c : D → D → ℕ, (∀ i, c i i = 0) → (∀ {i j k}, i ≤ j → j ≤ k →
    c i k ≤ max (c i j) (c j k) ∧ c i j ≤ max (c i k) (c j k)) →
    ∃ H : Set D, IsCofinal H ∧ ∃ m : ℕ, ∀ i ∈ H, ∀ j ∈ H, i ≤ j → c i j ≤ m

namespace BoundedSubadditive

theorem ici {D : Type u} [SemilatticeSup D] (hc : BoundedSubadditive D) (a : D) :
    BoundedSubadditive (Ici a) := by
  classical
  intro c c₀ sub
  let color (i j : D) := if hi : a ≤ i then if hj : a ≤ j then c ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  have zero (i : D) : color i i = 0 := by by_cases hi : a ≤ i <;> simp [color,hi,c₀]
  have ha {i j k : D} (hij : i ≤ j) (hjk : j ≤ k) :
      color i k ≤ max (color i j) (color j k) ∧ color i j ≤ max (color i k) (color j k) := by
    by_cases hi : a ≤ i
    · have hj := hi.trans hij
      have hk := hj.trans hjk
      simpa only [color,dif_pos hi,dif_pos hj,dif_pos hk] using
        sub (i := ⟨i,hi⟩) (j := ⟨j,hj⟩) (k := ⟨k,hk⟩) hij hjk
    · simp [color,hi]
  obtain ⟨H,cof,m,bdd⟩ := hc color zero ha
  refine ⟨Subtype.val ⁻¹' H,fun i => ?_,m,fun i hi j hj hij => ?_⟩
  · obtain ⟨j,hj,le⟩ := cof i.val
    exact ⟨⟨j,i.prop.trans le⟩,hj,le⟩
  · have hᵢ : a ≤ i.val := i.prop
    have hⱼ : a ≤ j.val := j.prop
    simpa only [color,dif_pos hᵢ,dif_pos hⱼ] using bdd i.val hi j.val hj hij

end BoundedSubadditive

/-- An inverse system of sets on a preorder. -/
structure InverseSets (D : Type u) [Preorder D] where
  obj : D → Type v
  res : ∀ {i j : D}, i ≤ j → obj j → obj i
  res_self : ∀ (i : D) (x : obj i), res (le_refl i) x = x
  res_comp : ∀ {i j k : D} (h : i ≤ j) (g : j ≤ k) (x : obj k), res h (res g x) = res (h.trans g) x

namespace InverseSets
variable {D : Type u} [SemilatticeSup D]
def Sections (T : InverseSets.{u,v} D) := {s : ∀ i, T.obj i // ∀ i j (h : i ≤ j), T.res h (s j) = s i}

/-- A section on a cofinal subset extends uniquely in values by restriction. -/
noncomputable def extend (T : InverseSets.{u,v} D) {H : Set D} (hc : IsCofinal H)
    (s : ∀ i, i ∈ H → T.obj i)
    (hs : ∀ i (hi : i ∈ H) j (hj : j ∈ H) (h : i ≤ j), T.res h (s j hj) = s i hi) : T.Sections := by
  classical
  have cofinal := hc
  choose f hf hle using cofinal
  let t (i : D) := T.res (hle i) (s _ (hf i))
  have eqn (i j : D) (hj : j ∈ H) (hij : i ≤ j) : t i = T.res hij (s j hj) := by
    obtain ⟨k,hk,le⟩ := hc (f i ⊔ j)
    have h₁ : f i ≤ k := le_sup_left.trans le
    have h₂ : j ≤ k := le_sup_right.trans le
    change T.res (hle i) (s _ (hf i)) = _
    rw [← hs _ (hf i) _ hk h₁,← hs _ hj _ hk h₂,T.res_comp,T.res_comp]
  refine ⟨t,fun i j hij => ?_⟩
  rw [eqn i (f j) (hf j) (hij.trans (hle j))]
  exact T.res_comp _ _ _

theorem extend_eq (T : InverseSets.{u,v} D) {H : Set D} (hc : IsCofinal H) (s hs) (i : D) (hi : i ∈ H) :
    (T.extend hc s hs).val i = s i hi :=
  hs i hi _ (hc i).choose_spec.1 (hc i).choose_spec.2

/-- The coloring argument in the proof of Theorem 2.1.  Only finitely many coordinates
fail to have a section through the chosen value at a fixed index. -/
theorem finite_exceptions {B : Type w} (hc : BoundedSubadditive D) (T : B → InverseSets.{u,v} D)
    (y : ∀ b i, (T b).obj i)
    (finiteDiff : ∀ {i j : D} (h : i ≤ j), {b | (T b).res h (y b j) ≠ y b i}.Finite)
    (a : D) : {b | ¬ ∃ s : (T b).Sections, s.val a = y b a}.Finite := by
  classical
  by_contra hfin
  let Bad := {b | ¬ ∃ s : (T b).Sections, s.val a = y b a}
  let e : ℕ ↪ Bad := Set.Infinite.natEmbedding _ hfin
  let b (n : ℕ) : B := (e n).val
  have binj : Injective b := Subtype.val_injective.comp e.injective
  let diff {i j : D} (h : i ≤ j) := {n | (T (b n)).res h (y (b n) j) ≠ y (b n) i}
  have ft {i j : D} (h : i ≤ j) : (diff h).Finite := (finiteDiff h).preimage binj.injOn
  let color (i j : D) := if h : i ≤ j then (ft h).toFinset.sup id else 0
  have crit {i j : D} (h : i ≤ j) {n : ℕ} (hn : color i j < n) : (T (b n)).res h (y (b n) j) = y (b n) i := by
    by_contra hh
    have hm := Finset.le_sup (f := id) ((ft h).mem_toFinset.mpr hh)
    exact (not_lt_of_ge hm) (by simpa only [color,dif_pos h] using hn)
  have cself (i : D) : color i i = 0 := by
    have he : (ft (le_refl i)).toFinset = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
      (fun n h => ((ft _).mem_toFinset.mp h) ((T (b n)).res_self i _))
    simp [color,he]
  have sub {i j k : D} (h : i ≤ j) (g : j ≤ k) : color i k ≤ max (color i j) (color j k) ∧
      color i j ≤ max (color i k) (color j k) := by
    constructor
    · simp only [color,dif_pos (h.trans g),Finset.sup_le_iff]
      intro n hn
      by_contra! fail
      change max (color i j) (color j k) < n at fail
      have eij := crit h (lt_of_le_of_lt (le_max_left _ _) fail)
      have ejk := crit g (lt_of_le_of_lt (le_max_right _ _) fail)
      exact ((ft _).mem_toFinset.mp hn) (by rw [← (T _).res_comp h g,ejk,eij])
    · simp only [color,dif_pos h,Finset.sup_le_iff]
      intro n hn
      by_contra! fail
      change max (color i k) (color j k) < n at fail
      have eik := crit (h.trans g) (lt_of_le_of_lt (le_max_left _ _) fail)
      have ejk := crit g (lt_of_le_of_lt (le_max_right _ _) fail)
      exact ((ft _).mem_toFinset.mp hn) (by rw [← ejk,(T _).res_comp h g,eik])
  obtain ⟨H,hH,m,hm⟩ := hc color cself sub
  obtain ⟨d,hd,had⟩ := hH a
  let n := max m (color a d) + 1
  have hnm : m < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hnd : color a d < n := Nat.lt_succ_of_le (le_max_right _ _)
  have compat : ∀ i (hi : i ∈ H) j (hj : j ∈ H) (h : i ≤ j), (T (b n)).res h (y (b n) j) = y (b n) i :=
    fun i hi j hj h => crit h ((hm i hi j hj h).trans_lt hnm)
  let s := (T (b n)).extend hH (fun i _ => y (b n) i) compat
  apply (e n).prop
  refine ⟨s,?_⟩
  have ed : s.val d = y (b n) d := (T (b n)).extend_eq _ _ _ _ hd
  rw [← s.prop a d had,ed]
  exact crit had hnd

end InverseSets
end Cotorsion
