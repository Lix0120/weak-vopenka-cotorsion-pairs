import WvpCpc.Colorings.GuessingRelations

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u
variable {B D : Type u} [CompleteBooleanAlgebra B] [SemilatticeSup D]

noncomputable section

omit [SemilatticeSup D] in
private theorem force_le {q : B} {a v : D → B} (h : SubsetAt q a v) {p : B} (hp : p ≤ q) {x : D} (hx : p ≤ a x) :
    p ≤ v x := (le_inf hp hx).trans (h x)

private theorem bound_mono {p q : B} (hq : q ≤ p) {a : D → B} {y : D} (h : AboveAt p a y) : AboveAt q a y :=
  fun z hz => h z (fun eq => hz (bot_unique ((inf_le_inf_right _ hq).trans eq.le)))

namespace GuessingAt
variable {κ : Cardinal.{u}} {b : B} {c : Coloring D} {d : D} (N : GuessingAt (query (B := B) c) b d)
variable (cc : ChainCondition κ (Pos B)) (hk : ℵ₀ ≤ κ)
variable (upper : ∀ a : Set D, #a ≤ κ → BddAbove a)

include cc hk upper in
theorem directed : ∀ q ≤ b, q ≠ ⊥ → ∀ a : D → B, CountableAt q a → SubsetAt q a N.E →
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ y, r ≤ N.E y ∧ AboveAt r a y := by
  intro q hq hn a hc ha
  obtain ⟨t,ht,hn',v,hm,hv,sub⟩ := N.internal hq hn ha hc
  obtain ⟨E,hE⟩ := ground_bound_countable cc hk upper t v hv
  obtain ⟨r,hr,hrn,y,hy,hle⟩ := N.bound_in (ht.trans hq) hn' hm E hE
  refine ⟨r,hr.trans ht,hrn,y,hy,fun x hx => hle x (fun eq => ?_)⟩
  exact hx (bot_unique ((le_inf inf_le_left ((inf_le_inf_right _ hr).trans (sub x))).trans eq.le))

include cc hk upper in
theorem bounded_name (hn : b ≠ ⊥) (T : D) (hT : AboveAt b N.E T) :
    ∃ q ≤ b, q ≠ ⊥ ∧ ∃ H : D → B, ∃ n, (∀ x, q ≤ ⨆ y : Ici x, H y.val) ∧
      ∀ x y : D, x ≤ y → n < c.c x y → q ⊓ H x ⊓ H y = ⊥ := by
  classical
  let A (n : ℕ) := masked (c.B n T) N.E
  have cover (x : D) : b ⊓ N.E x ≤ ⨆ n, A n x := by
    by_cases h : b ⊓ N.E x = ⊥
    · simp [h]
    · exact le_iSup_of_le (c.c x T) (by have hx : x ∈ c.B (c.c x T) T := ⟨hT x h,le_rfl⟩; simp [A,masked,hx])
  obtain ⟨n,q,hq,hqn,cof⟩ := boolean_cofinal_cover b hn N.E A cover (N.directed cc hk upper)
  have subA : SubsetAt q (A n) N.E := fun x => by by_cases h : x ∈ c.B n T <;> simp [A,masked,h]
  obtain ⟨r,hr,hrn,H,hm,he⟩ := N.guess hq hqn subA (fun s hs hsn v hv hcount => by
    obtain ⟨w,hw⟩ := ground_bound_countable cc hk upper s v hcount
    obtain ⟨t,ht,htn,y,hy,hvbound⟩ := N.bound_in (hs.trans hq) hsn hv w hw
    obtain ⟨z,hz⟩ := dense_iSup (fun z : Ici y => A n z.val) ((le_inf (ht.trans hs) hy).trans (cof y)) htn
    let k := t ⊓ A n z.val
    have kt : k ≤ t := inf_le_left
    have hz' : z.val ∈ c.B n T := by
      by_contra h
      exact hz (by simp [A,masked,h])
    have ke : k ≤ N.E z.val := (show k ≤ A n z.val from inf_le_right).trans_eq (if_pos hz')
    have ks := kt.trans ht
    obtain ⟨j,hj,hjn,hcut⟩ := N.cut_in n (ks.trans (hs.trans hq)) hz (ks.trans hv) ke
    have jv := subset_mono (hj.trans ks) (N.countable_subset (hs.trans hq) hv hcount)
    have hcut' : EqAt j (masked (c.B n z.val) v) (fun x => A n x ⊓ v x) := by
      apply eqAt_of_inf
      intro x
      by_cases nul : j ⊓ v x = ⊥
      · by_cases hx : x ∈ c.B n z.val
        · rw [masked,if_pos hx,nul,inf_left_comm,nul,inf_bot_eq]
        · rw [masked,if_neg hx,inf_bot_eq,inf_left_comm,nul,inf_bot_eq]
      have hxy : x ≤ y := bound_mono (hj.trans kt) hvbound x nul
      have rz := Set.ext_iff.mp (c.restriction hz') x
      have iff : x ∈ c.B n z.val ↔ x ∈ c.B n T :=
        ⟨fun h => (rz.mpr h).1,fun h => rz.mp ⟨h,hxy.trans z.prop⟩⟩
      by_cases hx : x ∈ c.B n z.val
      · simp only [masked,if_pos hx,A,if_pos (iff.mp hx)]
        rw [inf_left_comm,inf_eq_right.mpr (jv x)]
      · have hxt : x ∉ c.B n T := fun h => hx (iff.mpr h)
        simp [masked,A,hx,hxt]
    exact ⟨j,hj.trans ks,hjn,N.extensional ((hj.trans ks).trans (hs.trans hq)) hcut' hcut⟩)
  have hc : CofinalIn r N.E H := by
    intro x
    apply (le_iff_dense _ _).mpr
    intro s hs hsn
    have sr := hs.trans inf_le_left
    obtain ⟨y,hy⟩ := dense_iSup (fun z : Ici x => A n z.val) ((le_inf (sr.trans hr) (hs.trans inf_le_right)).trans (cof x)) hsn
    let t := s ⊓ A n y.val
    have tr : t ≤ r := (show t ≤ s from inf_le_left).trans sr
    have hH : t ≤ H y.val := (force_le he.2 tr (show t ≤ A n y.val from inf_le_right)).trans inf_le_left
    exact ⟨t,inf_le_left,hy,hH.trans (le_iSup (fun z : Ici x => H z.val) y)⟩
  refine ⟨r,hr.trans hq,hrn,H,n,N.reflect_cof (hr.trans hq) hm hc,N.reflect_bound n (hr.trans hq) hm ?_⟩
  intro s hs hsn x y ex hx ey hy hxy
  have mem (z : D) (hez : s ≤ N.E z) (hHz : s ≤ H z) : z ∈ c.B n T := by
    by_contra h
    have ha := force_le he.1 hs (le_inf hHz hez)
    exact hsn (bot_unique (by simpa [A,masked,h] using ha))
  exact c.B_bound (mem x ex hx) (mem y ey hy) hxy

end GuessingAt

theorem bounded_name_of_reflection {κ : Cardinal.{u}} {μ : Ordinal.{u}} (hk : ℵ₀ ≤ κ)
    (hμ : μ ≤ (Order.succ κ).ord) (c : Coloring D) (d : D) {b : B} (hb : b ≠ ⊥) (h : ReflectsGuessing b μ)
    (cc : ChainCondition κ (Pos B)) (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) :
    ∃ q ≤ b, q ≠ ⊥ ∧ ∃ H : D → B, ∃ n, (∀ x, q ≤ ⨆ y : Ici x, H y.val) ∧
      ∀ x y : D, x ≤ y → n < c.c x y → q ⊓ H x ⊓ H y = ⊥ := by
  obtain ⟨p,hp,hn,N,α,hα,enum⟩ := h D d QueryIndex (query (B := B) c) b le_rfl hb
  have small : #α.toType ≤ κ := by
    rw [mk_toType]
    exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (hα.trans_le hμ))
  obtain ⟨T,hT⟩ := ground_bound cc hk upper small p N.E enum
  obtain ⟨q,hq,hr,rest⟩ := N.bounded_name cc hk upper hn T hT
  exact ⟨q,hq.trans hp,hr,rest⟩

end
end Cotorsion.Colorings.BooleanNames
