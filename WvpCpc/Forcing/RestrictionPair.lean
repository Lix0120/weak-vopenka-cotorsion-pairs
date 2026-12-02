import WvpCpc.Forcing.BooleanPair
import WvpCpc.Transfer.Orthogonal

namespace Cotorsion.Forcing.BooleanAction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped ZeroObject
universe u v w
noncomputable section
variable {B : Type w} [BooleanAlgebra B] {C : Type u} [Category.{v} C] [Abelian C]
variable (F : BooleanAction B C)

structure Restriction (b : B) (X : C) where
  obj : C
  i : obj ⟶ X
  p : X ⟶ obj
  i_p : i ≫ p = 𝟙 obj
  p_i : p ≫ i = (F.part b).app X
  inside : (F.part b).app obj = 𝟙 obj
  outside : (F.part bᶜ).app obj = 0

def restrict (b : B) (X : C) : F.Restriction b X := by
  choose V i p h using F.cut_exists b X
  exact ⟨V,i,p,h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem localIso_iff (b : B) (X Y : C) : F.LocalIso b X Y ↔
    Nonempty ((F.restrict b X).obj ≅ (F.restrict b Y).obj) := by
  let U := F.restrict b X
  let V := F.restrict b Y
  have upr : (F.part b).app X ≫ U.p = U.p := by rw [← U.p_i,assoc,U.i_p,comp_id]
  have vpr : (F.part b).app Y ≫ V.p = V.p := by rw [← V.p_i,assoc,V.i_p,comp_id]
  constructor
  · rintro ⟨f,g,hf,hg⟩
    refine ⟨{ hom := U.i ≫ f ≫ V.p, inv := V.i ≫ g ≫ U.p, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
    · simp only [assoc,← assoc V.p V.i,V.p_i]
      rw [← assoc ((F.part b).app Y) g U.p,show (F.part b).app Y ≫ g = g ≫ (F.part b).app X from ((F.part b).naturality g).symm]
      simp only [assoc,upr,← assoc f g,hf,upr,U.i_p]
      rfl
    · simp only [assoc,← assoc U.p U.i,U.p_i]
      rw [← assoc ((F.part b).app X) f V.p,show (F.part b).app X ≫ f = f ≫ (F.part b).app Y from ((F.part b).naturality f).symm]
      simp only [assoc,vpr,← assoc g f,hg,vpr,V.i_p]
      rfl
  · rintro ⟨e⟩
    refine ⟨U.p ≫ e.hom ≫ V.i,V.p ≫ e.inv ≫ U.i,?_,?_⟩
    · simp only [assoc,← assoc V.i V.p,V.i_p,id_comp,Iso.hom_inv_id_assoc,U.p_i]
    · simp only [assoc,← assoc U.i U.p,U.i_p,id_comp,Iso.inv_hom_id_assoc,V.p_i]

/-- Ext orthogonality over a Boolean value, using the modules restricted to that value. -/
def LocalExt (b : B) (X Y : C) : Prop := ExtOrth (F.restrict b X).obj (F.restrict b Y).obj

structure LocalCotorsionPair (A D : F.ClassName) : Prop where
  left : ∀ b X, b ≤ A.mem X ↔ ∀ c ≤ b, ∀ Y, c ≤ D.mem Y → F.LocalExt c X Y
  right : ∀ b Y, b ≤ D.mem Y ↔ ∀ c ≤ b, ∀ X, c ≤ A.mem X → F.LocalExt c X Y

/-- An extension splits on a Boolean value if and only if the restricted modules are orthogonal. -/
theorem localExt_iff_partial_sections (b : B) (X Y : C) : F.LocalExt b X Y ↔ F.Orth b X Y := by
  let U := F.restrict b X
  let V := F.restrict b Y
  constructor
  · intro h
    have hy : ExtOrth U.obj Y := by
      intro E j q w he
      obtain ⟨s,hs⟩ := F.orth_right_of_cut V.i V.p V.p_i h E j q w he
      exact ⟨s,hs.trans U.inside⟩
    exact F.orth_left_of_cut U.i U.p U.p_i hy
  · intro h
    have hy : ExtOrth U.obj Y := by
      intro E j q w he
      obtain ⟨j',w',hh⟩ := pullback_shortExact j q w he U.p
      obtain ⟨s,hs⟩ := h _ j' (pullback.snd q U.p) w' hh
      refine ⟨U.i ≫ s ≫ pullback.fst q U.p,?_⟩
      simp only [assoc,pullback.condition,← assoc s (pullback.snd q U.p),hs,← U.p_i,assoc,U.i_p,comp_id]
    intro E j q w he
    let S := ShortComplex.mk j q w
    obtain ⟨r,hr⟩ := ExtOrth.extend S he hy V.i
    let split := ShortComplex.Splitting.ofExactOfRetraction S he.exact (r ≫ V.p)
      (by rw [← assoc,hr,V.i_p]) he.epi_g
    exact ⟨split.s,split.s_g⟩


theorem orth_mono {b c : B} {X Y : C} (h : F.Orth b X Y) (hc : c ≤ b) : F.Orth c X Y := by
  intro E i q w he
  obtain ⟨s,hs⟩ := h E i q w he
  refine ⟨(F.part c).app X ≫ s,?_⟩
  rw [assoc,hs,← F.inf,inf_eq_left.mpr hc]

theorem local_external_pair (A D : F.ClassName) (h : F.LocalCotorsionPair A D) :
    IsCotorsionPair (fun X => A.mem X = ⊤) (fun Y => D.mem Y = ⊤) := by
  apply F.external_pair
  constructor
  · intro b X
    rw [h.left]
    exact ⟨fun H Y => (F.localExt_iff_partial_sections _ _ _).1 (H _ inf_le_left Y inf_le_right),
      fun H c hc Y hy => (F.localExt_iff_partial_sections _ _ _).2 (F.orth_mono (H Y) (le_inf hc hy))⟩
  · intro b Y
    rw [h.right]
    exact ⟨fun H X => (F.localExt_iff_partial_sections _ _ _).1 (H _ inf_le_left X inf_le_right),
      fun H c hc X hx => (F.localExt_iff_partial_sections _ _ _).2 (F.orth_mono (H X) (le_inf hc hx))⟩

/-- An extension of modules supported on a Boolean value is supported on the same value. -/
theorem supported_extension (b : B) (S : ShortComplex C) (he : S.ShortExact)
    (h₁ : (F.part b).app S.X₁ = 𝟙 S.X₁) (h₃ : (F.part b).app S.X₃ = 𝟙 S.X₃) :
    (F.part b).app S.X₂ = 𝟙 S.X₂ := by
  letI : Epi S.g := he.epi_g
  let e : S.X₂ ⟶ S.X₂ := (F.part b).app S.X₂
  let d : S.X₂ ⟶ S.X₂ := 𝟙 S.X₂ - e
  have hf : S.f ≫ d = 0 := by
    change S.f ≫ (𝟙 _ - _) = 0
    rw [Preadditive.comp_sub,comp_id,show S.f ≫ e = (F.part b).app S.X₁ ≫ S.f from (F.part b).naturality S.f,h₁]
    exact sub_eq_zero.mpr (Category.id_comp _).symm
  have hg : d ≫ S.g = 0 := by
    change (𝟙 _ - _) ≫ S.g = 0
    rw [Preadditive.sub_comp,id_comp,show e ≫ S.g = S.g ≫ (F.part b).app S.X₃ from ((F.part b).naturality S.g).symm,h₃]
    exact sub_eq_zero.mpr (Category.comp_id _).symm
  let t := he.exact.desc d hf
  have ht : S.g ≫ t = d := he.exact.g_desc d hf
  have nil : d ≫ d = 0 := calc
    d ≫ d = d ≫ (S.g ≫ t) := congrArg (d ≫ ·) ht.symm
    _ = 0 := by rw [← assoc,hg,zero_comp]
  have idem : e ≫ e = e := (F.inf b b S.X₂).symm.trans (by rw [inf_idem])
  have hd : d ≫ d = d := by
    change (𝟙 _ - e) ≫ (𝟙 _ - e) = _
    rw [Preadditive.sub_comp,id_comp,Preadditive.comp_sub,comp_id,idem,sub_self,sub_zero]
  exact (sub_eq_zero.mp (hd.symm.trans nil)).symm

end
end Cotorsion.Forcing.BooleanAction
