import WvpCpc.Colorings.ISP
import WvpCpc.Colorings.PIdeal

namespace Cotorsion.Colorings
open Set Cardinal InverseSystem.Material
universe u
variable {D : Type u} [SemilatticeSup D] [Nonempty D]

theorem bounded_of_isp {κ μ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (hm : ℵ₀ < μ) (hμ : μ ≤ Order.succ κ)
    (isp : ISP μ) (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) : BoundedSubadditive D := by
  classical
  let fallback : D := Classical.choice inferInstance
  let last (a : Set D) := if h : BddAbove a then h.choose else fallback
  let miss (a : Set D) := if h : ∃ x, ∀ y ∈ a, ¬x ≤ y then h.choose else fallback
  let point (v : ZFSet.{u}) := if h : ∃ x : D, element x = v then h.choose else fallback
  have get (x : D) : point (element x) = x := by
    rw [show point (element x) = (show ∃ y : D, element y = element x from ⟨x,rfl⟩).choose from dif_pos _]
    exact element_injective (show ∃ y : D, element y = element x from ⟨x,rfl⟩).choose_spec
  intro f diag sub
  let c : Coloring D := ⟨f,diag,sub⟩
  let bad (a : Set D) (n : ℕ) (z : D × D) := z.1 ∈ a ∧ z.2 ∈ a ∧ z.1 ≤ z.2 ∧ n < f z.1 z.2
  let pair (a : Set D) (n : ℕ) := if h : ∃ z, bad a n z then h.choose else (fallback,fallback)
  let op : (Bool ⊕ (ℕ ⊕ (ℕ × Bool))) → ZFSet.{u} → ZFSet.{u} → D ⊕ Set D
    | .inl false, a, _ => .inl (last (decode a))
    | .inl true, a, _ => .inl (miss (decode a))
    | .inr (.inl n), a, b => .inr (c.B n (point b) ∩ decode a)
    | .inr (.inr (n,false)), a, _ => .inl (pair (decode a) n).1
    | .inr (.inr (n,true)), a, _ => .inl (pair (decode a) n).2
  obtain ⟨N,M,hcard,hpt,hs,hun,href⟩ := model_of_isp hm isp op
  have operation (s : Bool ⊕ (ℕ ⊕ (ℕ × Bool))) (a : Set D) (ha : a ∈ N.sets) :=
    href s (code a) ((hs a).mp ha) (code Set.univ) hun
  apply c.bounded_of_guessing N (upper _ (Order.lt_succ_iff.mp (hcard.trans_le hμ)))
  · intro a ha hac
    have hb := upper a (hac.le_aleph0.trans hk)
    have hm := operation (.inl false) a ha
    change element (last (decode (code a))) ∈ M at hm
    rw [decode_code] at hm
    refine ⟨last a,(hpt _).mpr hm,?_⟩
    intro x hx
    exact (show last a ∈ upperBounds a by simpa [last,hb] using hb.choose_spec) hx
  · intro a ha x hx n
    have hh := href (.inr (.inl n)) (code a) ((hs a).mp ha) (element x) ((hpt x).mp hx)
    apply (hs _).mpr
    change code (c.B n (point (element x)) ∩ decode (code a)) ∈ M at hh
    simpa only [get,decode_code] using hh
  · intro a ha hcof
    by_contra hh
    have miss' : ∃ x, ∀ y ∈ a, ¬ x ≤ y := by simpa [IsCofinal] using hh
    have hm := operation (.inl true) a ha
    change element (miss (decode (code a))) ∈ M at hm
    rw [decode_code] at hm
    obtain ⟨y,hy,hle⟩ := hcof (miss a) ((hpt _).mpr hm)
    exact (show ∀ y ∈ a, ¬ miss a ≤ y by simpa [miss,miss'] using miss'.choose_spec) y hy.1 hle
  · intro a ha n hb x hx y hy hxy
    by_contra! hbad
    have ex : ∃ z, bad a n z := ⟨(x,y),hx,hy,hxy,hbad⟩
    have hh : bad a n (pair a n) := by dsimp only [pair]; rw [dif_pos ex]; exact ex.choose_spec
    have h₁ := operation (.inr (.inr (n,false))) a ha
    have h₂ := operation (.inr (.inr (n,true))) a ha
    change element (pair (decode (code a)) n).1 ∈ M at h₁
    change element (pair (decode (code a)) n).2 ∈ M at h₂
    rw [decode_code] at h₁ h₂
    exact (not_le_of_gt hh.2.2.2) (hb _ ⟨hh.1,(hpt _).mpr h₁⟩ _ ⟨hh.2.1,(hpt _).mpr h₂⟩ hh.2.2.1)

end Cotorsion.Colorings
