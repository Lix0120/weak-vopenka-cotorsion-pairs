import WvpCpc.Colorings.Restriction
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Aleph

namespace Cotorsion.Colorings
open Set Cardinal
universe u

structure PIdeal (D : Type u) where
  sets : Set (Set D)
  countable : ∀ a ∈ sets, a.Countable
  finite : ∀ a : Set D, a.Finite → a ∈ sets
  lower : ∀ a b, a ⊆ b → b ∈ sets → a ∈ sets
  union : ∀ a ∈ sets, ∀ b ∈ sets, a ∪ b ∈ sets
  diagonal : ∀ a : ℕ → Set D, (∀ j, a j ∈ sets) → ∃ b ∈ sets, ∀ j, (a j \ b).Finite

def PIdealDichotomy (D : Type u) :=
  ∀ I : PIdeal D, (∃ Y : Set D, ¬ Y.Countable ∧ ∀ a ⊆ Y, a.Countable → a ∈ I.sets) ∨
    ∃ Z : ℕ → Set D, (∀ x, ∃ n, x ∈ Z n) ∧ ∀ n a, a ⊆ Z n → a ∈ I.sets → a.Finite

namespace Coloring
variable {D : Type u} [SemilatticeSup D] (c : Coloring D)

def idealSets : Set (Set D) := {a | a.Countable ∧ ∀ C n, (a ∩ c.B n C).Finite}

theorem at_bound {a : Set D} {E : D} (ha : a.Countable) (hE : ∀ x ∈ a, x ≤ E) :
    a ∈ c.idealSets ↔ ∀ n, (a ∩ c.B n E).Finite := by
  refine ⟨fun h => h.2 E,fun h => ⟨ha,fun C n => ?_⟩⟩
  let t := C ⊔ E
  let m := max (max n (c.c C t)) (c.c E t)
  apply (h m).subset
  rintro x ⟨hx,hxc⟩
  have hxt : c.c x t ≤ max n (c.c C t) := (c.subadditive hxc.1 le_sup_left).1.trans (max_le_max hxc.2 le_rfl)
  exact ⟨hx,hE x hx,(c.subadditive (hE x hx) (show E ≤ t from le_sup_right)).2.trans (max_le_max hxt le_rfl)⟩

def pIdeal (upper : ∀ a : Set D, a.Countable → BddAbove a) : PIdeal D where
  sets := c.idealSets
  countable _ ha := ha.1
  finite a ha := ⟨ha.countable,fun _ _ => ha.subset inter_subset_left⟩
  lower _ _ h ha := ⟨ha.1.mono h,fun C n => (ha.2 C n).subset (inter_subset_inter_left _ h)⟩
  union a ha b hb := ⟨ha.1.union hb.1, fun C n => by rw [union_inter_distrib_right]; exact (ha.2 C n).union (hb.2 C n)⟩
  diagonal := by
    intro a ha
    obtain ⟨E,hE⟩ := upper (⋃ j, a j) (countable_iUnion (fun j => (ha j).1))
    let b := ⋃ j, a j \ c.B j E
    have hb : b.Countable := countable_iUnion (fun j => (ha j).1.mono diff_subset)
    have leE : ∀ x ∈ b, x ≤ E := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hE (mem_iUnion.mpr ⟨j,hj.1⟩)
    refine ⟨b,(c.at_bound hb leE).mpr (fun n => ?_),fun j => ?_⟩
    · apply (Set.finite_iUnion (fun j : Fin n => (ha j.val).2 E n)).subset
      rintro x ⟨hx,hb₁⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      have lt : j < n := lt_of_not_ge (fun h => hj.2 ⟨hb₁.1,hb₁.2.trans h⟩)
      exact mem_iUnion.mpr ⟨⟨j,lt⟩,hj.1,hb₁⟩
    · apply ((ha j).2 E j).subset
      rintro x ⟨hx,hn⟩
      exact ⟨hx,Classical.byContradiction (fun h => hn (mem_iUnion.mpr ⟨j,hx,h⟩))⟩

/-- For a set orthogonal to the P-ideal, the set of colors below each bound is finite. -/
theorem bounded_orthogonal {Z : Set D} (hZ : ∀ a ⊆ Z, a ∈ c.idealSets → a.Finite) (E : D) :
    ∃ n : ℕ, ∀ x ∈ Z, x ≤ E → c.c x E ≤ n := by
  classical
  let T := (fun x => c.c x E) '' (Z ∩ Iic E)
  choose f hf he using fun i : T => i.prop
  let a := range f
  have hsub : a ⊆ Z := by rintro _ ⟨i,rfl⟩; exact (hf i).1
  have leE : ∀ x ∈ a, x ≤ E := by rintro _ ⟨i,rfl⟩; exact (hf i).2
  have ha : a ∈ c.idealSets := (c.at_bound (countable_range _) leE).mpr fun n => by
    let b := {i : T | i.val ≤ n}
    have bfin : b.Finite := (finite_le_nat n).preimage Subtype.val_injective.injOn
    apply (bfin.image f).subset
    rintro _ ⟨⟨i,rfl⟩,hb⟩
    exact ⟨i,(he i).symm.trans_le hb.2,rfl⟩
  obtain ⟨n,hn⟩ := ((hZ a hsub ha).image (fun x => c.c x E)).bddAbove
  refine ⟨n,fun x hx hxE => ?_⟩
  let j : T := ⟨c.c x E,⟨x,⟨hx,hxE⟩,rfl⟩⟩
  exact hn ⟨f j,mem_range_self j,he j⟩

theorem bounded_of_countable_cover {Z : ℕ → Set D} (cover : ∀ x, ∃ n, x ∈ Z n)
    (hZ : ∀ n a, a ⊆ Z n → a ∈ c.idealSets → a.Finite)
    (upper : ∀ a : Set D, a.Countable → BddAbove a) :
    ∃ H : Set D, IsCofinal H ∧ ∃ n, ∀ x ∈ H, ∀ y ∈ H, x ≤ y → c.c x y ≤ n := by
  let H (p : ℕ × ℕ) := {y | y ∈ Z p.1 ∧ ∀ x ∈ Z p.1, x ≤ y → c.c x y ≤ p.2}
  have hcov : ∀ y, ∃ p, y ∈ H p := by
    intro y
    obtain ⟨i,hi⟩ := cover y
    obtain ⟨n,hn⟩ := c.bounded_orthogonal (hZ i) y
    exact ⟨(i,n),hi,hn⟩
  obtain ⟨p,hp⟩ := cofinal_of_cover (fun f : ℕ × ℕ → D => by
    obtain ⟨y,hy⟩ := upper (range f) (countable_range f)
    exact ⟨y,fun i => hy (mem_range_self i)⟩) hcov
  exact ⟨H p,hp,p.2,fun _ hx _ hy hxy => hy.2 _ hx.1 hxy⟩

theorem no_uncountable {Y : Set D} (hu : ∀ a : Set D, #a ≤ ℵ₁ → BddAbove a)
    (hY : ∀ a ⊆ Y, a.Countable → a ∈ c.idealSets) : Y.Countable := by
  classical
  by_contra hn
  obtain ⟨e⟩ : Nonempty ((ℵ₁ : Cardinal.{u}).out ↪ Y) := by
    change #((ℵ₁ : Cardinal.{u}).out) ≤ #Y
    rw [mk_out]
    exact le_of_not_gt (fun h => hn ((countable_iff_lt_aleph_one Y).mpr h))
  let f : (ℵ₁ : Cardinal.{u}).out → D := fun i => (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let Z := range f
  have hZ : #Z = ℵ₁ := by simpa [Z] using mk_range_eq_of_injective hf
  obtain ⟨E,hE⟩ := hu Z hZ.le
  have hfin (n : ℕ) : (Z ∩ c.B n E).Finite := by
    by_contra hi
    let g := Set.Infinite.natEmbedding _ hi
    let a : ℕ → D := fun i => (g i).val
    have ha : range a ⊆ Z ∩ c.B n E := by rintro _ ⟨i,rfl⟩; exact (g i).prop
    have hY' : Z ⊆ Y := by rintro _ ⟨i,rfl⟩; exact (e i).prop
    have hgood := hY (range a) (ha.trans (inter_subset_left.trans hY')) (countable_range a)
    have hsmall : (range a).Finite := (hgood.2 E n).subset fun x hx => ⟨hx,(ha hx).2⟩
    exact ((infinite_range_iff (Subtype.val_injective.comp g.injective)).mpr inferInstance) hsmall
  have hc : (⋃ n, Z ∩ c.B n E).Countable := countable_iUnion (fun n => (hfin n).countable)
  have hcount : Z.Countable := hc.mono (fun x hx => Set.mem_iUnion_of_mem (c.c x E) (show x ∈ Z ∩ c.B (c.c x E) E from ⟨hx,hE hx,le_rfl⟩))
  exact (ne_of_lt ((countable_iff_lt_aleph_one Z).mp hcount)) hZ

end Coloring

theorem bounded_of_pid {D : Type u} [SemilatticeSup D] (h : PIdealDichotomy D)
    (upper : ∀ a : Set D, #a ≤ ℵ₁ → BddAbove a) : BoundedSubadditive D := by
  intro f diag sub
  let c : Coloring D := ⟨f,diag,sub⟩
  have hc (a : Set D) (ha : a.Countable) : BddAbove a := upper a ((countable_iff_lt_aleph_one a).mp ha).le
  rcases h (c.pIdeal hc) with ⟨Y,hY,hh⟩|⟨Z,hcover,hort⟩
  · exact (hY (c.no_uncountable upper hh)).elim
  · exact c.bounded_of_countable_cover hcover hort hc

theorem smallSets_upper {κ : Cardinal.{u}} {X : Type u} (hk : ℵ₀ ≤ κ)
    (a : Set (OneRing.SmallSets κ X)) (ha : #a ≤ κ) : BddAbove a := by
  let s := ⋃ i : a, i.val.val
  have h := Cardinal.mk_iUnion_le_lift (fun i : a => i.val.val)
  simp only [lift_id] at h
  have hs : #s ≤ κ := h.trans ((mul_le_mul' ha (ciSup_le' fun i : a => i.val.prop)).trans_eq (mul_eq_self hk))
  exact ⟨⟨s,hs⟩,fun x hx => Set.subset_iUnion (fun i : a => i.val.val) (⟨x,hx⟩ : a)⟩

theorem smallSets_bounded_of_pid {κ : Cardinal.{u}} {X : Type u} (hk : ℵ₁ ≤ κ)
    (hp : PIdealDichotomy (OneRing.SmallSets κ X)) : BoundedSubadditive (OneRing.SmallSets κ X) := by
  letI : Fact (ℵ₀ ≤ κ) := ⟨aleph0_lt_aleph_one.le.trans hk⟩
  apply bounded_of_pid hp
  exact fun a ha => smallSets_upper Fact.out a (ha.trans hk)

end Cotorsion.Colorings
