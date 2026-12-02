import WvpCpc.Forcing.DenseSite
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Zorn

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u v
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u}

abbrev Pos (B : Type v) [Bot B] := {b : B // b ≠ ⊥}

/-- A partial name for an element of a ground set. -/
structure Element (B : Type v) [CompleteBooleanAlgebra B] (D : Type u) where
  val : D → B
  disjoint : Pairwise (fun x y => Disjoint (val x) (val y))

def Element.support (f : Element B D) : B := ⨆ x, f.val x

def SubsetAt (b : B) (S T : D → B) : Prop := ∀ x, b ⊓ S x ≤ T x
def EqAt (b : B) (S T : D → B) : Prop := SubsetAt b S T ∧ SubsetAt b T S

/-- Countability by a name for a partial enumeration with domain in ω. -/
def CountableAt (b : B) (S : D → B) : Prop :=
  ∃ f : ℕ → Element B D, ∀ x, b ⊓ S x ≤ ⨆ n, (f n).val x

/-- Finiteness is locally witnessed by finite subsets of the ground set. -/
def FiniteAt (b : B) (S : D → B) : Prop :=
  ∀ d ≤ b, d ≠ ⊥ → ∃ e ≤ d, e ≠ ⊥ ∧ ∃ T : Finset D, ∀ x ∉ T, Disjoint e (S x)

theorem le_iff_dense (a b : B) : a ≤ b ↔ ∀ d ≤ a, d ≠ ⊥ → ∃ e ≤ d, e ≠ ⊥ ∧ e ≤ b := by
  refine ⟨fun h d hd hn => ⟨d,le_rfl,hn,hd.trans h⟩,?_⟩
  intro h
  by_contra hn
  have nz : a ⊓ bᶜ ≠ ⊥ := fun hz => hn (by simpa using (le_compl_iff_disjoint_right.2 (disjoint_iff.2 hz)))
  obtain ⟨e,he,en,eb⟩ := h _ inf_le_left nz
  exact en (bot_unique (by simpa using le_inf eb (he.trans inf_le_right)))

theorem nonzero_inf_iSup {I : Type*} (d : B) (b : I → B) (h : d ⊓ (⨆ i, b i) ≠ ⊥) :
    ∃ i, d ⊓ b i ≠ ⊥ := by
  by_contra! hn
  exact h (by simp only [inf_iSup_eq,iSup_eq_bot,hn,implies_true])

theorem dense_iSup {I : Type*} (b : I → B) {d : B} (hd : d ≤ ⨆ i, b i) (hn : d ≠ ⊥) :
    ∃ i, d ⊓ b i ≠ ⊥ := nonzero_inf_iSup d b (by rwa [inf_eq_left.2 hd])

def check (S : Set D) (x : D) : B := by classical exact if x ∈ S then ⊤ else ⊥

theorem subsetAt_check {b : B} {S : D → B} {T : Set D} : SubsetAt b S (check T) ↔
    ∀ x ∉ T, Disjoint b (S x) := by
  classical
  constructor
  · intro H x hx
    exact disjoint_iff.2 (bot_unique (by simpa [check,hx] using H x))
  · intro H x
    by_cases hx : x ∈ T
    · simp [check,hx]
    · simpa [check,hx] using (disjoint_iff.1 (H x hx)).le

theorem subset_refl (b : B) (S : D → B) : SubsetAt b S S := fun _ => inf_le_right

theorem subset_mono {a b : B} (h : a ≤ b) {S T : D → B} (hs : SubsetAt b S T) :
    SubsetAt a S T := fun x => (inf_le_inf_right _ h).trans (hs x)

theorem subset_trans {b : B} {S T U : D → B} (h : SubsetAt b S T) (k : SubsetAt b T U) :
    SubsetAt b S U := fun x => (le_inf inf_le_left (h x)).trans (k x)

theorem countable_mono {a b : B} (h : a ≤ b) {S : D → B} (hs : CountableAt b S) :
    CountableAt a S := by
  obtain ⟨f,hf⟩ := hs
  exact ⟨f,fun x => (inf_le_inf_right _ h).trans (hf x)⟩

theorem countable_subset {b : B} {S T : D → B} (h : SubsetAt b S T) (hc : CountableAt b T) :
    CountableAt b S := by
  obtain ⟨f,hf⟩ := hc
  exact ⟨f,fun x => (le_inf inf_le_left (h x)).trans (hf x)⟩

theorem countable_iUnion {b : B} (S : ℕ → D → B) (h : ∀ n, CountableAt b (S n)) :
    CountableAt b (fun x => ⨆ n, S n x) := by
  choose f hf using h
  refine ⟨fun n => f n.unpair.1 n.unpair.2,fun x => ?_⟩
  rw [inf_iSup_eq]
  refine iSup_le (fun n => (hf n x).trans (iSup_le fun m => ?_))
  exact le_iSup_of_le (Nat.pair n m) (by simp)

theorem finite_mono {a b : B} (h : a ≤ b) {S : D → B} (hs : FiniteAt b S) :
    FiniteAt a S := fun d hd => hs d (hd.trans h)

theorem finite_subset {b : B} {S T : D → B} (h : SubsetAt b S T) (ht : FiniteAt b T) :
    FiniteAt b S := by
  intro d hd hn
  obtain ⟨e,he,en,F,hF⟩ := ht d hd hn
  refine ⟨e,he,en,F,fun x hx => ?_⟩
  apply disjoint_iff.2
  have ht' : e ⊓ S x ≤ T x := ((inf_le_inf_right _ (he.trans hd))).trans (h x)
  exact bot_unique ((le_inf inf_le_left ht').trans (disjoint_iff.1 (hF x hx)).le)

theorem finite_sup {b : B} {S T : D → B} (hS : FiniteAt b S) (hT : FiniteAt b T) :
    FiniteAt b (fun x => S x ⊔ T x) := by
  classical
  intro d hd hn
  obtain ⟨e,he,en,F,hF⟩ := hS d hd hn
  obtain ⟨f,hf,fn,G,hG⟩ := hT e (he.trans hd) en
  refine ⟨f,hf.trans he,fn,F ∪ G,fun x hx => ?_⟩
  simp only [Finset.mem_union,not_or] at hx
  exact disjoint_sup_right.2 ⟨(hF x hx.1).mono_left hf,hG x hx.2⟩

/-- Disjoint refinement of all possible ground values of an element name. -/
def select (S : D → B) : Element B D := by
  classical
  let v (x : D) := S x ⊓ (⨆ y : {z // WellOrderingRel z x}, S y.val)ᶜ
  refine ⟨v,fun x y hxy => ?_⟩
  have h (x y : D) (h : WellOrderingRel x y) : Disjoint (v x) (v y) := by
    apply (disjoint_compl_right.mono_left (show v x ≤ ⨆ z : {a // WellOrderingRel a y}, S z.val from
      inf_le_left.trans (le_iSup (fun z : {a // WellOrderingRel a y} => S z.val) ⟨x,h⟩))).mono_right inf_le_right
  rcases (trichotomous_of WellOrderingRel x y) with hl|he|hr
  · exact h _ _ hl
  · exact (hxy he).elim
  · exact (h _ _ hr).symm

theorem select_le (S : D → B) (x : D) : (select S).val x ≤ S x := inf_le_left

theorem select_support (S : D → B) : (select S).support = ⨆ x, S x := by
  apply le_antisymm (iSup_mono (select_le S))
  apply iSup_le
  intro x
  induction x using (IsWellFounded.wf (α := D) (r := WellOrderingRel)).induction with
  | h x ih =>
    let t := ⨆ y : {z // WellOrderingRel z x}, S y.val
    have ht : t ≤ (select S).support := iSup_le (fun y => ih y.val y.prop)
    calc
      S x ≤ t ⊔ (S x ⊓ tᶜ) := by rw [sup_inf_left,sup_compl_eq_top,inf_top_eq]; exact le_sup_right
      _ ≤ (select S).support := sup_le ht (le_iSup (select S).val x)

end
end Cotorsion.Colorings.BooleanNames
