import WvpCpc.Ineffable.Family

namespace Cotorsion.Ineffable
open Set Ordinal Classical CategoryTheory
universe u
noncomputable section
variable {θ α β κ : O.{u}} {U : O.{u} → Set O.{u}} {P : Type*} [Preorder P]

def agreementSet (κ : O.{u}) (U : O.{u} → Set O.{u}) : Set O.{u} :=
  {ξ | ξ < κ ∧ I ξ ∧ U ξ = U κ ∩ Iio ξ}

namespace Name.Critical
variable {n : Name P U θ β α} (d : Critical n κ)
include d

theorem reflection (hω : ω < κ) (hU : ∀ ξ, U ξ ⊆ Iio ξ) :
    I κ ∧ CompletelyIneffable κ (agreementSet κ U) := by
  have hF := d.list_family
  have hI : I κ := hF.completelyIneffable hω hF.univ
  refine ⟨hI,hF.completelyIneffable hω ⟨fun _ h => h.1,?_⟩⟩
  obtain ⟨q,hq,s,hs,hm⟩ := d.univ
  let B := cut β (U κ)
  obtain ⟨r,hr,b,hb⟩ := n.sets_dense q B
  have hIval : n.sets r (cut β I) (cut α I) := n.constant r .ineffables
  have hList : n.lists r (atList β U) (atList α U) := n.constant r .givenList
  have hd := n.agreement hList hb
  have target : κ ∈ (eqSet (atList α U) b).val := by
    refine ⟨d.le_target,?_⟩
    rw [n.restrict_at hb d.fixed]
    simp [atList,d.le_target,B,cut_val (fun _ hx => ((hU κ hx).le.trans (d.le_target.trans d.le_source)))]
  let W := Iio κ ∩ (I ∩ (eqSet (atList β U) B).val)
  have hcut : cut β (eqSet (atList β U) B).val = eqSet (atList β U) B := Subtype.ext (cut_val (eqSet _ _).prop)
  have hw : d.positive W := by
    refine ⟨r,hr.trans hq,cap s (cap (cut α I) (eqSet (atList α U) b)),?_,hm,⟨hI,d.le_target⟩,target⟩
    dsimp only [W]
    rw [cut_cap,cut_cap,hcut]
    exact n.intersect (n.mono hr hs) (n.intersect hIval hd)
  apply d.upward _ hw
  intro ξ hξ
  refine ⟨hξ.1,hξ.2.1,?_⟩
  have he := hξ.2.2.2
  change (atList β U).entry ξ = B.val ∩ Iio ξ at he
  simpa [atList,hξ.2.2.1,inter_eq_left.mpr (hU ξ),B,cut_val (fun _ hx => (hU κ hx).le.trans (d.le_target.trans d.le_source))] using he

end Name.Critical

private def height (θ i : O.{u}) : O.{u} := θ + i

private theorem down_self (α : O.{u}) (v : Raw α) : down α v = v := by
  cases v with
  | inl v => exact congrArg Sum.inl (Subtype.ext (Name.cut_val v.prop))
  | inr A =>
    apply congrArg Sum.inr
    apply ListAt.ext
    intro ξ
    by_cases h : ξ ≤ α
    · exact down_entry A h
    · rw [(downList α A).above _ (lt_of_not_ge h),A.above _ (lt_of_not_ge h)]

private theorem no_upward {θ α β : O.{u}} {U : O.{u} → Set O.{u}} (h : α < β) {P : Type u} [Preorder P] [Nonempty P]
    (n : Name P U θ α β)
    (agree : ∀ (m : Name P U θ β β) {p x y}, m.decides p x y →
      y = (restriction (θ := θ) U (le_refl β)).toFun x) : False := by
  let f := restriction (θ := θ) U h.le
  let m := n.precomp f
  let x : Raw β := .inl (atom β β)
  let z : Raw β := .inl (emptySet β)
  have hcut : down α x = down α z := by
    apply congrArg Sum.inl
    apply Subtype.ext
    ext ξ
    change ((ξ ∈ {β} ∧ ξ ≤ β) ∧ ξ ≤ α) ↔ (ξ ∈ (∅ : Set O) ∧ ξ ≤ α)
    exact iff_of_false (fun hv => (not_le_of_gt h) ((Set.mem_singleton_iff.mp hv.1.1) ▸ hv.2)) (fun hv => hv.1)
  have eq : f.toFun (code x) = f.toFun (code z) := by simp [f,restriction,hcut]
  obtain ⟨p,_,y,hy⟩ := n.exists_value (Classical.arbitrary P) (f.toFun (code x))
  have hx : m.decides p (code x) y := hy
  have hz : m.decides p (code z) y := by change n.decides p (f.toFun (code z)) y; rw [← eq]; exact hy
  have hboth := (agree m hx).symm.trans (agree m hz)
  have hraw : x = z := code.injective (by simpa only [restriction,Equiv.symm_apply_apply,down_self] using hboth)
  have hempty : (atom β β).val = (emptySet β).val := congrArg Subtype.val (Sum.inl.inj hraw)
  have hm : β ∈ (atom β β).val := ⟨mem_singleton _,(show β ≤ β from le_rfl)⟩
  rw [hempty] at hm
  exact hm

/-- Corollary 3.2 for a class list with entries below each index. -/
theorem reflection_of_genericWeakVopenka (hg : GenericWeakVopenka.{u}) (θ : O.{u}) (U : O.{u} → Set O.{u})
    (hU : ∀ ξ, U ξ ⊆ Iio ξ) : ∃ κ > θ, I κ ∧ CompletelyIneffable κ (agreementSet κ U) := by
  by_contra hn
  let δ := max θ ω
  let H (i : O.{u}) := structureAt U δ (height δ i)
  have hm : StrictMono (height δ) := fun _ _ h => add_lt_add_left h _
  have agree {i j : O.{u}} (h : i ≤ j) {P : Type u} [Preorder P] (n : Name P U δ (height δ j) (height δ i))
      {p x y} (hd : n.decides p x y) : y = (restriction (θ := δ) U (hm.monotone h)).toFun x := by
    by_contra bad
    obtain ⟨κ,hκ,hb,hfix⟩ := n.exists_critical (hm.monotone h) hd bad
    have hab : δ ≤ height δ i := Ordinal.le_add_right δ i
    have hδ := n.bad_above hab hb
    obtain ⟨q,b,hb',hmiss⟩ := hb
    let d : Name.Critical n κ := ⟨hm.monotone h,hκ,hfix,q,b,hb',hmiss⟩
    exact hn ⟨κ,(le_max_left _ _).trans_lt hδ,d.reflection ((le_max_right _ _).trans_lt hδ) hU⟩
  let t : Generic.Counterexample (@arity δ) := {
    obj := H
    hom := fun h => restriction U (hm.monotone h)
    agree := by intro i j h P _ n p x y hd; exact agree h n hd
    le_of_name := fun {i j} _ _ _ n => by
      by_contra bad
      exact no_upward (hm (lt_of_not_ge bad)) n (agree (le_refl i)) }
  exact (hg (@arity δ)).false t

end
end Cotorsion.Ineffable
