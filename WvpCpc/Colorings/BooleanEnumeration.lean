import WvpCpc.Colorings.BooleanCountable

namespace Cotorsion.Colorings.BooleanNames
open Set
universe u v w
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u}
variable (I : Type w) (S : D → B)

def enumeration : I → Element B D :=
  (IsWellFounded.wf (α := I) (r := WellOrderingRel)).fix
    (fun i f => select (fun x => S x ⊓ (⨆ j : {a // WellOrderingRel a i}, (f j.val j.prop).val x)ᶜ))

theorem enumeration_eq (i : I) : enumeration I S i =
    select (fun x => S x ⊓ (⨆ j : {a // WellOrderingRel a i}, (enumeration I S j.val).val x)ᶜ) := by
  unfold enumeration
  rw [WellFounded.fix_eq (IsWellFounded.wf (α := I) (r := WellOrderingRel))]

def enumerated (x : D) : B := ⨆ i, (enumeration I S i).val x

theorem enumeration_le (i : I) (x : D) : (enumeration I S i).val x ≤ S x := by
  rw [enumeration_eq]
  exact (select_le _ x).trans inf_le_left

theorem enumeration_disjoint (x : D) : Pairwise (fun i j => Disjoint ((enumeration I S i).val x) ((enumeration I S j).val x)) := by
  have h {i j : I} (hij : WellOrderingRel i j) : Disjoint ((enumeration I S i).val x) ((enumeration I S j).val x) := by
    conv_rhs => rw [enumeration_eq]
    apply (disjoint_compl_right.mono_left (le_iSup (fun k : {a // WellOrderingRel a j} => (enumeration I S k.val).val x) ⟨i,hij⟩)).mono_right
    exact (select_le _ x).trans inf_le_right
  intro i j hne
  rcases trichotomous_of WellOrderingRel i j with hij|eq|hji
  · exact h hij
  · exact (hne eq).elim
  · exact (h hji).symm

theorem residual_support (x : D) (i : I) : S x ⊓ (enumerated I S x)ᶜ ≤ (enumeration I S i).support := by
  conv_rhs => rw [enumeration_eq,select_support]
  apply le_iSup_of_le x
  apply inf_le_inf_left
  exact compl_le_compl (iSup_le fun j => le_iSup (fun k => (enumeration I S k).val x) j.val)

def indexOf (f : Element B D) : Element B I where
  val i := ⨆ x, (enumeration I S i).val x ⊓ f.val x
  disjoint := by
    intro i j hn
    apply iSup_disjoint_iff.2
    intro x
    apply disjoint_iSup_iff.2
    intro y
    by_cases h : x = y
    · subst y; exact (enumeration_disjoint I S x hn).mono inf_le_left inf_le_left
    · exact (f.disjoint h).mono inf_le_right inf_le_right

theorem countable_indices {b : B} (h : CountableAt b (enumerated I S))
    (total : ∀ i, b ≤ (enumeration I S i).support) : CountableAt b (check (univ : Set I)) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun n => indexOf I S (f n),fun i => ?_⟩
  apply inf_le_left.trans
  calc
    b = b ⊓ (⨆ x, (enumeration I S i).val x) := (inf_eq_left.2 (total i)).symm
    _ = _ := inf_iSup_eq _ _
    _ ≤ _ := iSup_le (fun x => ?_)
  have he (x : D) : (enumeration I S i).val x ≤ enumerated I S x := le_iSup (fun j => (enumeration I S j).val x) i
  have hm : b ⊓ (enumeration I S i).val x ≤ ⨆ n, (f n).val x :=
    (inf_le_inf_left _ (he x)).trans (hf x)
  calc
    b ⊓ (enumeration I S i).val x ≤ (enumeration I S i).val x ⊓ (⨆ n, (f n).val x) := le_inf inf_le_right hm
    _ = _ := inf_iSup_eq _ _
    _ ≤ _ := iSup_mono (fun n => le_iSup (fun x => (enumeration I S i).val x ⊓ (f n).val x) x)

theorem countable_if_no_injection {b : B} (h : CountableAt b (enumerated I S))
    (unc : ∀ d ≤ b, d ≠ ⊥ → ¬ CountableAt d (check (univ : Set I))) : CountableAt b S := by
  apply countable_subset (T := enumerated I S) _ h
  intro x
  apply (le_iff_dense _ _).2
  intro d hd dn
  by_contra! bad
  have hd' : d ≤ (enumerated I S x)ᶜ := le_compl_iff_disjoint_right.2 (disjoint_iff.2 (by
    by_contra hn
    exact bad (d ⊓ enumerated I S x) inf_le_left hn inf_le_right))
  exact unc d (hd.trans inf_le_left) dn (countable_indices I S (countable_mono (hd.trans inf_le_left) h)
    (fun i => (le_inf (hd.trans inf_le_right) hd').trans (residual_support I S x i)))

end
end Cotorsion.Colorings.BooleanNames
