import WvpCpc.Colorings.BooleanNames
import Mathlib.Order.CompleteLattice.Finset

namespace Cotorsion.Colorings.BooleanNames
open Set
universe u v w
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u} {I : Type w}

def Element.mix (t : Element B I) (f : I → Element B D) : Element B D where
  val x := ⨆ i, t.val i ⊓ (f i).val x
  disjoint := by
    intro x y hxy
    apply iSup_disjoint_iff.2
    intro i
    apply disjoint_iSup_iff.2
    intro j
    by_cases h : i = j
    · subst j
      exact ((f i).disjoint hxy).mono inf_le_right inf_le_right
    · exact (t.disjoint h).mono inf_le_left inf_le_left

theorem countable_local {b : B} {S : D → B}
    (h : ∀ c ≤ b, c ≠ ⊥ → ∃ d ≤ c, d ≠ ⊥ ∧ CountableAt d S) : CountableAt b S := by
  let I := {d : B // CountableAt d S}
  let v (i : I) := i.val
  let t := select v
  have hb : b ≤ t.support := by
    rw [show t.support = ⨆ i, v i from select_support v]
    apply (le_iff_dense _ _).2
    intro c hc hn
    obtain ⟨d,hd,dn,yes⟩ := h c hc hn
    exact ⟨d,hd,dn,le_iSup v ⟨d,yes⟩⟩
  choose f hf using fun i : I => i.prop
  refine ⟨fun n => t.mix (fun i => f i n),fun x => ?_⟩
  apply ((inf_le_inf_right (S x) hb)).trans
  change (⨆ i, t.val i) ⊓ S x ≤ _
  rw [iSup_inf_eq]
  apply iSup_le
  intro i
  have hi : t.val i ⊓ S x ≤ ⨆ n, (f i n).val x :=
    (inf_le_inf_right _ (select_le v i)).trans (hf i x)
  calc
    t.val i ⊓ S x ≤ t.val i ⊓ ⨆ n, (f i n).val x := le_inf inf_le_left hi
    _ = _ := inf_iSup_eq _ _
    _ ≤ _ := iSup_mono (fun n => le_iSup_of_le i le_rfl)

theorem finite_local {b : B} {S : D → B}
    (h : ∀ c ≤ b, c ≠ ⊥ → ∃ d ≤ c, d ≠ ⊥ ∧ FiniteAt d S) : FiniteAt b S := by
  intro c hc hn
  obtain ⟨d,hd,dn,hS⟩ := h c hc hn
  obtain ⟨e,he,en,w,hw⟩ := hS d le_rfl dn
  exact ⟨e,he.trans hd,en,w,hw⟩

theorem finite_check (b : B) (T : Finset D) : FiniteAt b (check (T : Set D)) := by
  intro d _ hn
  refine ⟨d,le_rfl,hn,T,fun x hx => ?_⟩
  simp [check,hx]

def Element.pure (x : D) : Element B D := by
  classical
  exact ⟨fun y => if y = x then ⊤ else ⊥,fun y z hyz => by
    by_cases hy : y = x
    · subst y
      simp [Ne.symm hyz]
    · simp [hy]⟩

theorem countable_check (b : B) (T : Set D) (hc : T.Countable) : CountableAt b (check T) := by
  classical
  rcases T.eq_empty_or_nonempty with he|hn
  · subst T
    refine ⟨fun _ => ⟨fun _ => ⊥,fun _ _ _ => disjoint_bot_left⟩,?_⟩
    simp [check]
  · obtain ⟨f,ef⟩ := hc.exists_eq_range hn
    refine ⟨fun n => Element.pure (f n),fun x => ?_⟩
    by_cases hx : x ∈ T
    · obtain ⟨i,hi⟩ := ef ▸ hx
      apply le_iSup_of_le i
      simp [Element.pure,hi]
    · simp [check,hx]

theorem countable_of_finite {b : B} {S : D → B} (h : FiniteAt b S) : CountableAt b S := by
  apply countable_local
  intro c hc hn
  obtain ⟨d,hd,dn,T,ht⟩ := h c hc hn
  exact ⟨d,hd,dn,countable_subset (subsetAt_check.2 ht) (countable_check d _ T.finite_toSet.countable)⟩

theorem finite_of_element (b : B) (f : Element B D) : FiniteAt b f.val := by
  classical
  intro d _ dn
  by_cases h : d ⊓ f.support = ⊥
  · refine ⟨d,le_rfl,dn,∅,fun x _ => (disjoint_iff.2 h).mono_right (le_iSup f.val x)⟩
  · obtain ⟨x,hx⟩ := nonzero_inf_iSup d f.val h
    exact ⟨d ⊓ f.val x,inf_le_left,hx,{x},fun y hy =>
      (f.disjoint (show x ≠ y from fun he => hy (by simp [he]))).mono_left inf_le_right⟩

theorem finite_iSup_finset (a : Finset I) (T : I → D → B) (b : B) (h : ∀ i ∈ a, FiniteAt b (T i)) :
    FiniteAt b (fun x => ⨆ i ∈ a, T i x) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    intro d _ hd
    refine ⟨d,le_rfl,hd,∅,fun _ _ => ?_⟩
    simp
  | @insert i a hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.iSup_insert] using finite_sup h₁ h₂

end
end Cotorsion.Colorings.BooleanNames
