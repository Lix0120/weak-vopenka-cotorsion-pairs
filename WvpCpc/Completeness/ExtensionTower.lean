import WvpCpc.Completeness.Recursion
import WvpCpc.Tower.Theorem
import WvpCpc.Transfer.CotorsionPair

namespace Cotorsion
open CategoryTheory CategoryTheory.Limits Order
open scoped ZeroObject
universe u
noncomputable section
variable {S : Type u} [Ring S] {A B : ModuleCat.{u} S → Prop} (hAB : IsCotorsionPair A B)

private structure ExtensionChoice (A B : ModuleCat.{u} S → Prop) (X : ModuleCat.{u} S) extends SuccessorStep X where
  K : ModuleCat.{u} S
  j : K ⟶ middle
  zero : j ≫ map = 0
  right : B K
  shortExact : (ShortComplex.mk j map zero).ShortExact
  stop : (∃ s : X ⟶ middle, s ≫ map = 𝟙 X) → A X

include hAB in
private theorem extensionChoice (X : ModuleCat.{u} S) : Nonempty (ExtensionChoice A B X) := by
  classical
  by_cases hx : A X
  · have hb : B 0 := (hAB.right_iff _).mpr (fun Y _ Z j p h he => by
      letI : IsIso p := he.isIso_g_iff.mpr (isZero_zero _)
      exact ⟨inv p,IsIso.inv_hom_id _⟩)
    let j : (0 : ModuleCat.{u} S) ⟶ X := 0
    let T := ShortComplex.mk j (𝟙 X) (by simp [j])
    have exact' := (T.exact_iff_mono (show T.f = 0 from rfl)).mpr (inferInstanceAs (Mono (𝟙 X)))
    exact ⟨⟨⟨X,𝟙 X⟩,0,j,T.zero,hb,ShortComplex.ShortExact.mk' exact' (inferInstanceAs (Mono j)) (inferInstanceAs (Epi (𝟙 X))),fun _ => hx⟩⟩
  · have hn : ¬ ∀ Y, B Y → ExtOrth X Y := fun h => hx ((hAB.left_iff X).mpr h)
    push_neg at hn
    obtain ⟨K,hK,hn⟩ := hn
    unfold ExtOrth at hn
    push_neg at hn
    obtain ⟨Y,j,p,w,he,hns⟩ := hn
    exact ⟨⟨⟨Y,p⟩,K,j,w,hK,he,fun ⟨s,hs⟩ => (hns s hs).elim⟩⟩

private theorem transfer_middle {K P X Z : ModuleCat.{u} S} (e : Z ≅ P) (j : K ⟶ P) (p : P ⟶ X)
    (w : j ≫ p = 0) (he : (ShortComplex.mk j p w).ShortExact) :
    ∃ w' : (j ≫ e.inv) ≫ (e.hom ≫ p) = 0,
      (ShortComplex.mk (j ≫ e.inv) (e.hom ≫ p) w').ShortExact := by
  let T := ShortComplex.mk j p w
  have w' : (j ≫ e.inv) ≫ (e.hom ≫ p) = 0 := by simpa using w
  let T' := ShortComplex.mk (j ≫ e.inv) (e.hom ≫ p) w'
  let eq : T ≅ T' := ShortComplex.isoMk (Iso.refl _) e.symm (Iso.refl _) (by simp [T,T']) (by simp [T,T'])
  exact ⟨w',ShortComplex.shortExact_of_iso eq he⟩

include hAB in
/-- The continuous tower of Corollary 1.2. Each successor map is nonsplit until the current module
is in A. For a module in A, the successor map is the identity. -/
theorem IsCotorsionPair.exists_extensionTower (M : ModuleCat.{u} S) :
    ∃ (P : Ordinal.{u} → ModuleCat.{u} S) (T : InverseSystem S (fun i => ↥(P i))), P 0 = M ∧
      (∀ i, IsSuccLimit i → Function.Bijective (T.toLimit i)) ∧
      (∀ i, ∃ (K : ModuleCat.{u} S) (j : K ⟶ P (succ i)) (w : j ≫ ModuleCat.ofHom (T.map (le_succ i)) = 0),
        B K ∧ (ShortComplex.mk j _ w).ShortExact) ∧
      ∀ i, (∃ s : P i →ₗ[S] P (succ i), (T.map (le_succ i)).comp s = LinearMap.id) → A (P i) := by
  classical
  let c (X : ModuleCat.{u} S) := (extensionChoice hAB X).some
  let E (X : ModuleCat.{u} S) := (c X).toSuccessorStep
  let P := SuccessorStep.stage E M
  let T := SuccessorStep.tower E M
  refine ⟨P,T,SuccessorStep.stage_zero E M,fun i hi => SuccessorStep.tower_continuous E M hi,?_,?_⟩
  · intro i
    let e := eqToIso (SuccessorStep.stage_succ E M i)
    obtain ⟨w',he⟩ := transfer_middle e (c (P i)).j (c (P i)).map (c (P i)).zero (c (P i)).shortExact
    have hp : ModuleCat.ofHom (T.map (le_succ i)) = e.hom ≫ (c (P i)).map := SuccessorStep.tower_succ E M i
    refine ⟨(c (P i)).K,(c (P i)).j ≫ e.inv,by rw [hp]; exact w', (c (P i)).right,?_⟩
    simpa only [hp] using he
  · rintro i ⟨s,hs⟩
    apply (c (P i)).stop
    let e := eqToIso (SuccessorStep.stage_succ E M i)
    refine ⟨ModuleCat.ofHom s ≫ e.hom,?_⟩
    have hp : ModuleCat.ofHom (T.map (le_succ i)) = e.hom ≫ (c (P i)).map := SuccessorStep.tower_succ E M i
    rw [Category.assoc,← hp]
    exact ModuleCat.hom_ext hs

theorem stopped_extensionTower {R : Type u} [Ring R] {A B : ModuleCat.{u} Rᵐᵒᵖ → Prop}
    (hc : ModuleTowerHasSection.{u}) (h : IsCotorsionPair A B) (M : ModuleCat.{u} Rᵐᵒᵖ) :
    ∃ (P : Ordinal.{u} → ModuleCat.{u} Rᵐᵒᵖ) (T : InverseSystem Rᵐᵒᵖ (fun i => ↥(P i))) (η : Ordinal.{u}),
      P 0 = M ∧ A (P η) ∧ (∀ i, IsSuccLimit i → Function.Bijective (T.toLimit i)) ∧
      ∀ i, ∃ (K : ModuleCat.{u} Rᵐᵒᵖ) (j : K ⟶ P (succ i)) (w : j ≫ ModuleCat.ofHom (T.map (le_succ i)) = 0),
        B K ∧ (ShortComplex.mk j _ w).ShortExact := by
  obtain ⟨P,T,h₀,hlim,hstep,hstop⟩ := h.exists_extensionTower M
  obtain ⟨η,hs⟩ := hc R (fun i => ↥(P i)) T hlim
  exact ⟨P,T,η,h₀,hstop η hs,hlim,hstep⟩

end
end Cotorsion
