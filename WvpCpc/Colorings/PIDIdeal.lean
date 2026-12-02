import WvpCpc.Colorings.BooleanCountable
import WvpCpc.Colorings.Restriction

namespace Cotorsion.Colorings.BooleanNames
open Set
universe u v
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u}

/-- A name for a P-ideal of countable subsets of the ground set D below b. -/
structure PIdealOn (B : Type v) [CompleteBooleanAlgebra B] (D : Type u) (b : B) (U : D → B := fun _ => ⊤) where
  mem : B → (D → B) → Prop
  mono : ∀ {c d S}, d ≤ c → mem c S → mem d S
  of_dense : ∀ {c S}, c ≤ b → (∀ d ≤ c, d ≠ ⊥ → ∃ e ≤ d, e ≠ ⊥ ∧ mem e S) → mem c S
  countable : ∀ {c S}, c ≤ b → mem c S → CountableAt c S
  carrier : ∀ {c S}, c ≤ b → mem c S → SubsetAt c S U
  finite : ∀ {c S}, c ≤ b → SubsetAt c S U → FiniteAt c S → mem c S
  lower : ∀ {c S T}, c ≤ b → SubsetAt c S T → mem c T → mem c S
  union : ∀ {c S T}, c ≤ b → mem c S → mem c T → mem c (fun x => S x ⊔ T x)
  diagonal : ∀ {c}, c ≤ b → ∀ S : ℕ → D → B, (∀ n, mem c (S n)) →
    ∃ T, mem c T ∧ ∀ n, FiniteAt c (fun x => S n x ⊓ (T x)ᶜ)

/-- PID below a Boolean value, on a set name presented by a subset of ground indices. -/
def PIDAtOn (a : B) (U : D → B) : Prop :=
  ∀ b ≤ a, ∀ I : PIdealOn B D b U, ∀ c ≤ b, c ≠ ⊥ → ∃ d ≤ c, d ≠ ⊥ ∧
    ((∃ Y : D → B, SubsetAt d Y U ∧ (∀ e ≤ d, e ≠ ⊥ → ¬ CountableAt e Y) ∧
      ∀ e ≤ d, ∀ S : D → B, SubsetAt e S Y → CountableAt e S → I.mem e S) ∨
    ∃ Z : ℕ → D → B, (∀ i, SubsetAt d (Z i) U) ∧ (∀ x, d ⊓ U x ≤ ⨆ i, Z i x) ∧
      ∀ e ≤ d, ∀ i, ∀ S : D → B, SubsetAt e S (Z i) → I.mem e S → FiniteAt e S)

def PIDAt {B : Type u} [CompleteBooleanAlgebra B] (a : B) : Prop :=
  ∀ (D : Type u) (U : D → B), PIDAtOn a U

def ForcesPID (B : Type u) [CompleteBooleanAlgebra B] : Prop := PIDAt (⊤ : B)

end
end Cotorsion.Colorings.BooleanNames

namespace Cotorsion.Colorings.Coloring
open BooleanNames
universe u v
noncomputable section
variable {B : Type v} [CompleteBooleanAlgebra B] {D : Type u} [SemilatticeSup D] (c : Coloring D)

/-- The name for the intersection of S with the ground set Bₙ(E). -/
def colorPart (S : D → B) (n : ℕ) (E : D) (x : D) : B := by
  classical exact if x ∈ c.B n E then S x else ⊥

def colorIdeal (b : B) (S : D → B) :=
  CountableAt b S ∧ ∀ E n, FiniteAt b (c.colorPart S n E)

theorem colorPart_mono {b : B} {S T : D → B} (h : SubsetAt b S T) (E : D) (n : ℕ) :
    SubsetAt b (c.colorPart S n E) (c.colorPart T n E) := by
  classical
  intro x
  by_cases hx : x ∈ c.B n E <;> simp [colorPart,hx,h x]

theorem colorPart_le (b : B) (S : D → B) (n : ℕ) (E : D) : SubsetAt b (c.colorPart S n E) S := by
  classical
  intro x
  by_cases hx : x ∈ c.B n E <;> simp [colorPart,hx]

theorem at_ground_bound {b : B} {S : D → B} {E : D} (hc : CountableAt b S)
    (upper : ∀ x, b ⊓ S x ≠ ⊥ → x ≤ E) : c.colorIdeal b S ↔ ∀ n, FiniteAt b (c.colorPart S n E) := by
  classical
  refine ⟨fun h n => h.2 E n,fun h => ⟨hc,fun C n => ?_⟩⟩
  let t := C ⊔ E
  let m := max (max n (c.c C t)) (c.c E t)
  apply finite_subset (T := c.colorPart S m E) _ (h m)
  intro x
  by_cases hx : x ∈ c.B n C
  · by_cases hn : b ⊓ S x = ⊥
    · simp [colorPart,hx,hn]
    · have he := upper x hn
      have hxt : c.c x t ≤ max n (c.c C t) := (c.subadditive hx.1 le_sup_left).1.trans (max_le_max hx.2 le_rfl)
      have hm : x ∈ c.B m E := ⟨he,(c.subadditive he (show E ≤ t from le_sup_right)).2.trans (max_le_max hxt le_rfl)⟩
      simp [colorPart,hx,hm]
  · simp [colorPart,hx]

theorem colorIdeal_mono {a b : B} {S : D → B} (h : a ≤ b) (hm : c.colorIdeal b S) : c.colorIdeal a S :=
  ⟨countable_mono h hm.1,fun E n => finite_mono h (hm.2 E n)⟩

theorem colorIdeal_lower {b : B} {S T : D → B} (hs : SubsetAt b S T) (ht : c.colorIdeal b T) :
    c.colorIdeal b S := ⟨countable_subset hs ht.1,fun E n => finite_subset (c.colorPart_mono hs E n) (ht.2 E n)⟩

theorem colorIdeal_diag {b : B} (S : ℕ → D → B) (hS : ∀ n, c.colorIdeal b (S n))
    (upper : ∀ (d : B) (T : D → B), CountableAt d T → ∃ E : D, ∀ x, d ⊓ T x ≠ ⊥ → x ≤ E) :
    ∃ T, c.colorIdeal b T ∧ ∀ n, FiniteAt b (fun x => S n x ⊓ (T x)ᶜ) := by
  classical
  let U (x : D) := ⨆ j, S j x
  have hu : CountableAt b U := countable_iUnion S (fun j => (hS j).1)
  obtain ⟨E,he⟩ := upper b U hu
  let T (x : D) := ⨆ j, if x ∈ c.B j E then ⊥ else S j x
  have hTU (x : D) : T x ≤ U x := iSup_le (fun j => by
    by_cases h : x ∈ c.B j E
    · simp [h]
    · simpa [h,U] using le_iSup (fun i => S i x) j)
  have hct : CountableAt b T := countable_subset (fun x => inf_le_right.trans (hTU x)) hu
  refine ⟨T,(c.at_ground_bound hct (fun x hn => he x (fun hz => hn (bot_unique
    ((inf_le_inf_left _ (hTU x)).trans hz.le))))).2 ?_,?_⟩
  · intro n
    let W (j : ℕ) := c.colorPart (S j) n E
    apply finite_subset (T := fun x => ⨆ j ∈ Finset.range n, W j x) _
      (finite_iSup_finset _ W b (fun j _ => (hS j).2 E n))
    intro x
    by_cases hxn : x ∈ c.B n E
    · simp only [colorPart,hxn,if_pos,T,inf_iSup_eq]
      apply iSup_le
      intro j
      by_cases h : x ∈ c.B j E
      · simp [h]
      · have hj : j < n := lt_of_not_ge (fun hn => h ⟨hxn.1,hxn.2.trans hn⟩)
        simp only [h,if_false]
        exact le_iSup_of_le j (le_iSup_of_le (Finset.mem_range.2 hj) (by simp [W,colorPart,hxn]))
    · simp [colorPart,hxn]
  · intro n
    apply finite_subset (T := c.colorPart (S n) n E) _ ((hS n).2 E n)
    intro x
    by_cases h : x ∈ c.B n E
    · simpa only [colorPart,h,if_pos] using (inf_le_right.trans inf_le_left : b ⊓ (S n x ⊓ (T x)ᶜ) ≤ S n x)
    · have ht : S n x ≤ T x := le_iSup_of_le n (by simp [h])
      have he : S n x ⊓ (T x)ᶜ = ⊥ := disjoint_iff.1 (disjoint_compl_right.mono_left ht)
      simp [colorPart,h,he]

def forcedPIdeal (b : B)
    (upper : ∀ (d : B) (T : D → B), CountableAt d T → ∃ E : D, ∀ x, d ⊓ T x ≠ ⊥ → x ≤ E) :
    PIdealOn B D b where
  mem := c.colorIdeal
  mono h := c.colorIdeal_mono h
  of_dense _ h :=
    ⟨countable_local (fun d hd hn => by obtain ⟨e,he,en,hm⟩ := h d hd hn; exact ⟨e,he,en,hm.1⟩),
      fun E n => finite_local (fun d hd hn => by obtain ⟨e,he,en,hm⟩ := h d hd hn; exact ⟨e,he,en,hm.2 E n⟩)⟩
  countable _ hm := hm.1
  carrier _ _ _ := le_top
  finite _ _ h := ⟨countable_of_finite h,fun E n => finite_subset (c.colorPart_le _ _ n E) h⟩
  lower _ := c.colorIdeal_lower
  union {d S T} _ hS hT := by
    classical
    let A (n : ℕ) := if n = 0 then S else T
    have hA : ∀ n, CountableAt d (A n) := fun n => by by_cases e : n = 0 <;> simp [A,e,hS.1,hT.1]
    refine ⟨countable_subset (T := fun x => ⨆ n, A n x) (fun x => inf_le_right.trans
      (sup_le (le_iSup_of_le 0 (by simp [A])) (le_iSup_of_le 1 (by simp [A])))) (countable_iUnion A hA),?_⟩
    intro E n
    convert finite_sup (hS.2 E n) (hT.2 E n) using 1
    funext x
    by_cases h : x ∈ c.B n E <;> simp [colorPart,h]
  diagonal _ S h := c.colorIdeal_diag S h upper

end
end Cotorsion.Colorings.Coloring
