import WvpCpc.Precover.ComparablePairs
import WvpCpc.OneRing.Stages

namespace Cotorsion.Colorings
open Set Cardinal
universe u
variable {D : Type u} [SemilatticeSup D]

structure Coloring (D : Type u) [SemilatticeSup D] where
  c : D → D → ℕ
  diagonal : ∀ x, c x x = 0
  subadditive : ∀ {x y z}, x ≤ y → y ≤ z → c x z ≤ max (c x y) (c y z) ∧ c x y ≤ max (c x z) (c y z)

namespace Coloring
variable (c : Coloring D)

def B (n : ℕ) (z : D) := {x | x ≤ z ∧ c.c x z ≤ n}

theorem self_mem (n : ℕ) (z : D) : z ∈ c.B n z := ⟨le_rfl,(c.diagonal z).trans_le (Nat.zero_le _)⟩

theorem restriction {y z : D} {n : ℕ} (hy : y ∈ c.B n z) : c.B n z ∩ Iic y = c.B n y := by
  ext x
  constructor
  · rintro ⟨⟨_,hx⟩,hxy⟩
    exact ⟨hxy,(c.subadditive hxy hy.1).2.trans (max_le hx hy.2)⟩
  · rintro ⟨hxy,hc⟩
    exact ⟨⟨hxy.trans hy.1,(c.subadditive hxy hy.1).1.trans (max_le hc hy.2)⟩, hxy⟩

theorem B_bound {x y z : D} {n : ℕ} (hx : x ∈ c.B n z) (hy : y ∈ c.B n z) (h : x ≤ y) :
    c.c x y ≤ n := (c.subadditive h hy.1).2.trans (max_le hx.2 hy.2)

def hull (H : Set D) (n : ℕ) : Set D := {x | ∃ z ∈ H, x ∈ c.B n z}

theorem subset_hull (H : Set D) (n : ℕ) : H ⊆ c.hull H n := fun z hz => ⟨z,hz,c.self_mem n z⟩

theorem hull_restrict {H : Set D} {n : ℕ} (cof : IsCofinal H)
    (bound : ∀ x ∈ H, ∀ y ∈ H, x ≤ y → c.c x y ≤ n) {w : D} (hw : w ∈ H) :
    c.hull H n ∩ Iic w = c.B n w := by
  ext x
  constructor
  · rintro ⟨⟨z,hz,hxz⟩,hxw⟩
    obtain ⟨t,ht,hle⟩ := cof (z ⊔ w)
    have hzt : z ≤ t := le_sup_left.trans hle
    have hwt : w ≤ t := le_sup_right.trans hle
    have hxt : x ∈ c.B n t := ⟨hxz.1.trans hzt,(c.subadditive hxz.1 hzt).1.trans (max_le hxz.2 (bound z hz t ht hzt))⟩
    exact ⟨hxw,c.B_bound hxt ⟨hwt,bound w hw t ht hwt⟩ hxw⟩
  · exact fun h => ⟨⟨w,hw,h⟩,h.1⟩

theorem hull_bound {H : Set D} {n : ℕ} (cof : IsCofinal H)
    (bound : ∀ x ∈ H, ∀ y ∈ H, x ≤ y → c.c x y ≤ n) {x y : D} (hx : x ∈ c.hull H n)
    (hy : y ∈ c.hull H n) (h : x ≤ y) : c.c x y ≤ n := by
  obtain ⟨w,hw,hy⟩ := hy
  exact c.B_bound (c.hull_restrict cof bound hw ▸ ⟨hx,h.trans hy.1⟩) hy h

end Coloring

theorem cofinal_of_cover {D : Type u} [Preorder D] {ι : Type*} {H : ι → Set D} (upper : ∀ f : ι → D, ∃ y, ∀ i, f i ≤ y)
    (cover : ∀ x, ∃ i, x ∈ H i) : ∃ i, IsCofinal (H i) := by
  classical
  by_contra! h
  simp only [IsCofinal,not_forall,not_exists] at h
  choose f hf using h
  obtain ⟨y,hy⟩ := upper f
  obtain ⟨i,hi⟩ := cover y
  exact hf i y ⟨hi,hy i⟩

end Cotorsion.Colorings
