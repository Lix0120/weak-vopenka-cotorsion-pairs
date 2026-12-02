import WvpCpc.Coherent.Resolution
import WvpCpc.Coherent.Coherence
import WvpCpc.OneRing.Theorem

namespace Cotorsion
open CategoryTheory Cardinal OneRing Coherent
universe u

set_option maxHeartbeats 2400000 in
/-- Corollary A.1. -/
theorem corollary_A_1 (κ : Cardinal.{u}) (hκ : ℵ₁ ≤ κ)
    (hc : ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c) :
    ∃ (S : Type u) (_ : Ring S) (N : ModuleCat.{u} Sᵐᵒᵖ),
      RightCoherent S ∧ (∃ x : N, Submodule.span Sᵐᵒᵖ {x} = ⊤) ∧ Resolution S N ∧
      let prec := ∀ (A B : ModuleCat.{u} Sᵐᵒᵖ → Prop), IsCotorsionPair A B →
        ∃ (P : ModuleCat.{u} Sᵐᵒᵖ) (p : P ⟶ N), IsPrecover A p
      (WeakVopenka.{u} ↔ prec) ∧ (CPC.{u,u} ↔ prec) := by
  letI : Fact (ℵ₀ ≤ κ) := ⟨aleph0_lt_aleph_one.le.trans hκ⟩
  let P := representable (complete κ)
  let J := LinearMap.ker (Generic.aug P).hom
  let U := (R κ)ᵐᵒᵖ × J
  let G := Coherent.LargeSum U
  let S := Module.End (R κ)ᵐᵒᵖ G
  let N := phiObj G (kbar κ)
  let d : FreeSummand (A := (R κ)ᵐᵒᵖ) G := freeInCopower (∅ : Coherent.Index U)
  have hj : ∀ f : ModuleCat.of (R κ)ᵐᵒᵖ J ⟶ kbar κ, f = 0 := representable_hom_zero (complete κ)
  have hr : Resolution S N := resolution_of_summand (I := Coherent.Index U) (Generic.aug P)
    (Generic.aug_surjective P (fun c => hom_complete c.unop)) (toRegular (complete κ)) (fromRegular (complete κ))
    (regular_split (complete κ)) hj
  refine ⟨S,inferInstance,N,end_rightCoherent (A := (R κ)ᵐᵒᵖ) U,hr.cyclic,hr,?_⟩
  let prec := ∀ (A B : ModuleCat.{u} Sᵐᵒᵖ → Prop), IsCotorsionPair A B →
    ∃ (P : ModuleCat.{u} Sᵐᵒᵖ) (p : P ⟶ N), IsPrecover A p
  have hp : CPC.{u,u} → prec := fun h A B hAB => exists_precover_of_cpc h S A B hAB N
  have hw : prec → WeakVopenka.{u} := by
    intro h
    by_contra hn
    obtain ⟨T⟩ := graphTower_of_not_wvp κ hn
    apply Generic.no_precover_of_cardinal (N := N)
      (fun i => phiObj G (M κ (T.obj i))) (fun i => phiObj G (T.E i)) (fun i => phiObj G (T.K i))
      (fun i => phiMap G (T.ι i)) (fun i => phiMap G (T.ε i))
      (fun i => phiMap_injective G _ (T.ι_injective i)) _ _ _ _ h
    · intro i
      obtain ⟨w,hs⟩ := phi_shortExact G (T.kerι i) (T.ε i) _ (T.shortExact i)
        (phiMap_surjective _ (T.ε_surj i) hj)
      exact ⟨_,w,hs⟩
    · exact fun i j => d.extOrth (T.M_orthogonal i j ((boundedSubadditive_iff _).mpr (hc _ (T.large j))))
    · exact fun i => d.hom_zero (T.hom_zero i i)
    · intro c
      let i := Order.succ c.ord
      have lo : i ≤ (#(T.obj i).Vertex).ord := (Cardinal.ord_strictMono.comp T.mono_card).le_apply
      exact ⟨i,((Cardinal.ord_lt_ord.mp ((Order.lt_succ _).trans_le lo)).trans_le (vertex_card_le Fact.out _)).trans_le (d.card_le _)⟩
  exact ⟨⟨hp ∘ corollary_1_2,hw⟩,⟨hp,corollary_1_2 ∘ hw⟩⟩

end Cotorsion
