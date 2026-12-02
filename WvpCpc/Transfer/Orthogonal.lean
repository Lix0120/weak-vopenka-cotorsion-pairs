import WvpCpc.Transfer.CotorsionPair

namespace Cotorsion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem ExtOrth.of_iso {A B A' B' : C} (h : ExtOrth A B) (e : A ≅ A') (d : B ≅ B') :
    ExtOrth A' B' := by
  intro Z j p w he
  let S := ShortComplex.mk j p w
  let T := ShortComplex.mk (d.hom ≫ j) (p ≫ e.inv) (by simp [reassoc_of% w])
  let i : T ≅ S := ShortComplex.isoMk d (Iso.refl _) e
    (by simp [T, S]) (by simp [T, S])
  have hT := ShortComplex.shortExact_of_iso i.symm he
  obtain ⟨s, hs⟩ := h T.f T.g T.zero hT
  refine ⟨e.inv ≫ s, ?_⟩
  apply (cancel_mono e.inv).mp
  change s ≫ p ≫ e.inv = 𝟙 _ at hs
  simp [hs]

theorem ExtOrth.retract {A B : C} (h : ExtOrth A B) (S : ShortComplex C) (he : S.ShortExact)
    (e : A ≅ S.X₃) (d : B ≅ S.X₁) : ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 _ := by
  obtain ⟨s, hs⟩ := (h.of_iso e d) S.f S.g S.zero he
  let split := ShortComplex.Splitting.ofExactOfSection S he.exact s hs he.mono_f
  exact ⟨split.r, split.f_r⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- A short exact sequence ending in `V` splits if its image under the left adjoint
is short exact and `FV ⊥ B`. -/
theorem split_of_map_mono {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {V W : C} {B : D} [IsIso (adj.counit.app B)] (h : ExtOrth (F.obj V) B)
    (j : G.obj B ⟶ W) (p : W ⟶ V) (w : j ≫ p = 0) (he : (ShortComplex.mk j p w).ShortExact)
    (hm : Mono (F.map j)) : ∃ s : V ⟶ W, s ≫ p = 𝟙 _ := by
  letI := adj.isLeftAdjoint
  letI : Epi p := he.epi_g
  let S := ShortComplex.mk j p w
  have hS : (S.map F).ShortExact := ShortComplex.ShortExact.mk'
    (he.exact.map_of_epi_of_preservesCokernel F he.epi_g inferInstance)
    hm (inferInstanceAs (Epi (F.map p)))
  obtain ⟨r, hr⟩ := h.retract (S.map F) hS (Iso.refl _) (asIso (adj.counit.app B)).symm
  change F.map j ≫ r = 𝟙 _ at hr
  let t := adj.homEquiv _ _ (r ≫ adj.counit.app B)
  have ht : j ≫ t = 𝟙 _ := by
    rw [show j ≫ t = adj.homEquiv _ _ (F.map j ≫ r ≫ adj.counit.app B) from
      (adj.homEquiv_naturality_left _ _).symm, ← assoc, hr, id_comp]
    apply (adj.homEquiv _ _).symm.injective
    simp [Adjunction.homEquiv_symm_apply]
  let split := ShortComplex.Splitting.ofExactOfRetraction S he.exact t ht he.epi_g
  exact ⟨split.s, split.s_g⟩

end Cotorsion
