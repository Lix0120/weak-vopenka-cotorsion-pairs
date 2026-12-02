import WvpCpc.Transfer.Orthogonal

namespace Cotorsion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Salce's lemma uses an extension of an injective object by an object of the right class. -/
theorem ExtOrth.of_injective_quotient {A B Y I : C} [Injective I] (h : ExtOrth A B)
    (b : B ⟶ Y) (y : Y ⟶ I) (wy : b ≫ y = 0) (hy : (ShortComplex.mk b y wy).ShortExact) :
    ExtOrth A Y := by
  intro Z j p w he
  haveI : Mono j := he.mono_f
  haveI : Mono b := hy.mono_f
  haveI : Epi p := he.epi_g
  haveI : Epi y := hy.epi_g
  haveI := hy.epi_g
  haveI := he.epi_g
  let q := cokernel.π (b ≫ j)
  let r := hy.exact.desc (j ≫ q) (by rw [← assoc]; exact cokernel.condition _)
  have yr : y ≫ r = j ≫ q := hy.exact.g_desc _ _
  let p' := cokernel.desc (b ≫ j) p (by simp [w])
  have qp : q ≫ p' = p := cokernel.π_desc _ _ _
  haveI : Epi p' := epi_of_epi_fac qp
  have wr : r ≫ p' = 0 := (cancel_epi y).mp (by rw [← assoc, yr, assoc, qp, w, comp_zero])
  let S := ShortComplex.mk r p' wr
  have ex : S.Exact := S.exact_of_g_is_cokernel (CokernelCofork.IsColimit.ofπ' p' wr (fun k hk => by
    have hz : j ≫ q ≫ k = 0 := by rw [← assoc, ← yr, assoc, hk, comp_zero]
    let l := he.exact.desc (q ≫ k) hz
    refine ⟨l, (cancel_epi q).mp ?_⟩
    rw [← assoc, qp]
    exact he.exact.g_desc _ _))
  let t := Injective.factorThru y j
  have jt : j ≫ t = y := Injective.comp_factorThru _ _
  let t' := cokernel.desc (b ≫ j) t (by rw [assoc, jt, wy])
  have rt : r ≫ t' = 𝟙 _ := (cancel_epi y).mp (by rw [← assoc, yr, assoc, cokernel.π_desc, jt, comp_id])
  let split := ShortComplex.Splitting.ofExactOfRetraction S ex t' rt (inferInstanceAs (Epi p'))
  let T := ShortComplex.mk (b ≫ j) q (cokernel.condition _)
  have hT := ShortComplex.ShortExact.mk' (T.exact_of_g_is_cokernel (cokernelIsCokernel _))
    (inferInstanceAs (Mono (b ≫ j))) (inferInstanceAs (Epi q))
  obtain ⟨s, hs⟩ := h.lift _ _ T.zero hT split.s
  exact ⟨s, by rw [← qp, ← assoc, hs]; exact split.s_g⟩

/-- Salce's lemma in an abelian category with enough injectives. -/
theorem complete_of_precovers [EnoughInjectives C] {A B : C → Prop} (h : IsCotorsionPair A B)
    (hpre : ∀ X : C, ∃ (K P : C) (j : K ⟶ P) (p : P ⟶ X) (w : j ≫ p = 0),
      B K ∧ A P ∧ (ShortComplex.mk j p w).ShortExact) : IsComplete A B := by
  intro X
  refine ⟨hpre X, ?_⟩
  let i := Injective.ι X
  let c := cokernel.π i
  let S := ShortComplex.mk i c (cokernel.condition i)
  have hS := ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel (cokernelIsCokernel i))
    (inferInstanceAs (Mono (Injective.ι X))) (inferInstanceAs (Epi (cokernel.π i)))
  obtain ⟨K,P,b,p,w,hK,hP,he⟩ := hpre (cokernel i)
  obtain ⟨j,wj,hj⟩ := pullback_shortExact i c S.zero hS p
  obtain ⟨b',wb,hb⟩ := pullback_shortExact b p w he c
  refine ⟨pullback c p, P, j, pullback.snd c p, wj, (h.right_iff _).mpr ?_, hP, hj⟩
  intro A' hA
  have hk : ExtOrth A' K := (h.left_iff _).mp hA K hK
  intro Z j p₁ w₁ hs
  exact ExtOrth.of_iso (hk.of_injective_quotient b' _ wb hb) (Iso.refl _) (pullbackSymmetry p c) j p₁ w₁ hs

end Cotorsion
