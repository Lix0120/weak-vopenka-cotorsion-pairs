import WvpCpc.Colorings.BooleanDescent
namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u
variable {B D : Type u} [CompleteBooleanAlgebra B] [Preorder D]

def AboveAt (b : B) (A : D → B) (y : D) := ∀ x, b ⊓ A x ≠ ⊥ → x ≤ y

def CofinalIn (b : B) (E H : D → B) := ∀ x, b ⊓ E x ≤ ⨆ y : Ici x, H y.val

theorem boolean_cofinal_cover (b : B) (hb : b ≠ ⊥) (E : D → B) (H : ℕ → D → B)
    (cover : ∀ x, b ⊓ E x ≤ ⨆ n, H n x)
    (directed : ∀ q ≤ b, q ≠ ⊥ → ∀ A : D → B, CountableAt q A → SubsetAt q A E →
      ∃ r ≤ q, r ≠ ⊥ ∧ ∃ y, r ≤ E y ∧ AboveAt r A y) :
    ∃ n q, q ≤ b ∧ q ≠ ⊥ ∧ CofinalIn q E (H n) := by
  classical
  by_contra! hu
  let S (n : ℕ) (x : D) := ⨆ y : Ici x, H n y.val
  let W (n : ℕ) (x : D) := E x ⊓ (S n x)ᶜ
  have fail (n : ℕ) : b ≤ ⨆ x, W n x := by
    by_contra ht
    let q := b ⊓ (⨆ x, W n x)ᶜ
    have hn : q ≠ ⊥ := fun hh => ht (disjoint_compl_right_iff.mp (disjoint_iff.mpr hh))
    apply hu n q inf_le_left hn
    intro x
    apply disjoint_compl_right_iff.mp
    apply disjoint_iff.mpr
    rw [inf_assoc]
    exact disjoint_iff.mp ((disjoint_compl_left.mono_left (show q ≤ _ from inf_le_right)).mono_right (le_iSup (W n) x))
  let f (n : ℕ) := select (W n)
  let A : D → B := fun x => ⨆ n, (f n).val x
  have hcov (n : ℕ) : b ≤ ⨆ x, (f n).val x := (fail n).trans_eq (select_support _).symm
  have hA : SubsetAt b A E := fun x => inf_le_right.trans (iSup_le fun n => (select_le (W n) x).trans inf_le_left)
  obtain ⟨r,hr,hr',y,hy,hbound⟩ := directed b le_rfl hb A ⟨f,fun _ => inf_le_right⟩ hA
  obtain ⟨n,hs⟩ := dense_iSup (fun n => H n y) ((le_inf hr hy).trans (cover y)) hr'
  let s := r ⊓ H n y
  obtain ⟨x,ht⟩ := dense_iSup (fun x => (f n).val x) ((show s ≤ r from inf_le_left).trans (hr.trans (hcov n))) hs
  let t := s ⊓ (f n).val x
  have tr : t ≤ r := (show t ≤ s from inf_le_left).trans inf_le_left
  have ta : t ≤ A x := (show t ≤ (f n).val x from inf_le_right).trans (le_iSup (fun n => (f n).val x) n)
  have xy := hbound x (fun eq => ht (bot_unique ((le_inf tr ta).trans eq.le)))
  have tS : t ≤ S n x := ((show t ≤ s from inf_le_left).trans (show s ≤ H n y from inf_le_right)).trans (le_iSup (fun z : Ici x => H n z.val) ⟨y,xy⟩)
  have tn : t ≤ (S n x)ᶜ := (show t ≤ (f n).val x from inf_le_right).trans ((select_le (W n) x).trans inf_le_right)
  exact ht (bot_unique (by simpa using le_inf tS tn))

end Cotorsion.Colorings.BooleanNames
