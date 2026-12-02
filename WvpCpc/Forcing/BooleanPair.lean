import WvpCpc.Transfer.Presentation
import Mathlib.CategoryTheory.Idempotents.Basic

namespace Cotorsion.Forcing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open scoped ZeroObject
universe u v w
noncomputable section
variable (B : Type w) [BooleanAlgebra B] (C : Type u) [Category.{v} C] [Abelian C]

/-- The endomorphism that is the identity on a Boolean value and zero on its complement. -/
structure BooleanAction where
  part : B → (𝟭 C ⟶ 𝟭 C)
  top : ∀ X : C, (part ⊤).app X = 𝟙 X
  bot : ∀ X : C, (part ⊥).app X = 0
  inf : ∀ (b c : B) (X : C), (part (b ⊓ c)).app X = (part b).app X ≫ (part c).app X

namespace BooleanAction
variable {B C} (F : BooleanAction B C)

def LocalIso (b : B) (X Y : C) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = (F.part b).app X ∧ g ≫ f = (F.part b).app Y

/-- Boolean membership in a class of modules is invariant under local isomorphism. -/
structure ClassName where
  mem : C → B
  invariant : ∀ b X Y, F.LocalIso b X Y → b ⊓ mem X ≤ mem Y

/-- Every extension of X by Y has a section on the Boolean value b. -/
def Orth (b : B) (X Y : C) : Prop :=
  ∀ (Z : C) (i : Y ⟶ Z) (q : Z ⟶ X) (w : i ≫ q = 0), (ShortComplex.mk i q w).ShortExact →
    ∃ s : X ⟶ Z, s ≫ q = (F.part b).app X

theorem orth_of_extOrth {X Y : C} (h : ExtOrth X Y) (b : B) : F.Orth b X Y := by
  intro Z i q w he
  obtain ⟨s,hs⟩ := h i q w he
  exact ⟨(F.part b).app X ≫ s,by rw [assoc,hs]; exact Category.comp_id _⟩

theorem orth_top (X Y : C) : F.Orth ⊤ X Y ↔ ExtOrth X Y := by
  refine ⟨fun h Z i q w he => ?_,fun h => F.orth_of_extOrth h _⟩
  simpa only [F.top] using h Z i q w he

/-- Boolean interpretation of the two defining orthogonality equalities. -/
structure CotorsionPair (A D : F.ClassName) : Prop where
  left : ∀ b X, b ≤ A.mem X ↔ ∀ Y, F.Orth (b ⊓ D.mem Y) X Y
  right : ∀ b Y, b ≤ D.mem Y ↔ ∀ X, F.Orth (b ⊓ A.mem X) X Y

theorem cut_exists (b : B) (X : C) : ∃ (Y : C) (i : Y ⟶ X) (p : X ⟶ Y),
    i ≫ p = 𝟙 Y ∧ p ≫ i = (F.part b).app X ∧ (F.part b).app Y = 𝟙 Y ∧ (F.part bᶜ).app Y = 0 := by
  haveI : IsIdempotentComplete C :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent C).2 (fun _ _ _ => inferInstance)
  have idem : (F.part b).app X ≫ (F.part b).app X = (F.part b).app X :=
    (F.inf b b X).symm.trans (by rw [inf_idem])
  obtain ⟨Y,i,p,hi,hp⟩ := IsIdempotentComplete.idempotents_split X _ idem
  have eqn (c : B) : (F.part c).app Y = i ≫ (F.part c).app X ≫ p := by
    rw [show (F.part c).app X ≫ p = p ≫ (F.part c).app Y from ((F.part c).naturality p).symm,← assoc,hi,id_comp]
  refine ⟨Y,i,p,hi,hp,?_,?_⟩
  · rw [eqn b,← hp,← assoc,← assoc,hi,id_comp,hi]
  · have van : (F.part b).app X ≫ (F.part bᶜ).app X = 0 := by rw [← F.inf,inf_compl_eq_bot,F.bot]
    have fix : i ≫ (F.part b).app X = i := by rw [← hp,← assoc,hi,id_comp]
    rw [eqn,← fix,assoc,← assoc ((F.part b).app X),van,zero_comp,comp_zero]

theorem cut_mem (A : F.ClassName) (X Y : C) (b : B) (h : b ≤ A.mem X)
    (sub : F.LocalIso b X Y) (out : (F.part bᶜ).app Y = 0) (h₀ : A.mem 0 = ⊤) : A.mem Y = ⊤ := by
  have hb : b ≤ A.mem Y := (inf_eq_left.mpr h).symm ▸ A.invariant b X Y sub
  have hc : bᶜ ≤ A.mem Y := by
    have he := A.invariant bᶜ 0 Y ⟨0,0,Subsingleton.elim _ _,by simp [out]⟩
    simpa [h₀] using he
  exact top_unique (by simpa using sup_le hb hc)

theorem orth_right_of_cut {X Y Z : C} {b : B} (i : Z ⟶ Y) (p : Y ⟶ Z)
    (hp : p ≫ i = (F.part b).app Y) (h : ExtOrth X Z) : F.Orth b X Y := by
  intro E j q w he
  let S := ShortComplex.mk j q w
  letI : Epi q := he.epi_g
  obtain ⟨r,hr⟩ := h.extend S he p
  change j ≫ r = p at hr
  let v : E ⟶ E := (F.part b).app E
  let rr : E ⟶ Z := r
  let t : E ⟶ E := v - rr ≫ i ≫ j
  have zero : j ≫ t = 0 := by
    change j ≫ (v - rr ≫ i ≫ j) = _
    rw [Preadditive.comp_sub,← assoc j rr,show j ≫ rr = p from hr,← assoc,hp]
    exact sub_eq_zero.mpr ((F.part b).naturality j)
  let s := he.exact.desc t zero
  refine ⟨s,(cancel_epi q).mp ?_⟩
  rw [← assoc,he.exact.g_desc]
  change (_ - _) ≫ q = _
  rw [Preadditive.sub_comp,assoc,assoc,w,comp_zero,comp_zero,sub_zero]
  exact ((F.part b).naturality q).symm

theorem orth_left_of_cut {X Y Z : C} {b : B} (i : Z ⟶ X) (p : X ⟶ Z)
    (hp : p ≫ i = (F.part b).app X) (h : ExtOrth Z Y) : F.Orth b X Y := by
  intro E j q w he
  obtain ⟨s,hs⟩ := h.lift j q w he i
  exact ⟨p ≫ s,by rw [assoc,hs,hp]⟩

theorem external_pair (A D : F.ClassName) (h : F.CotorsionPair A D) :
    IsCotorsionPair (fun X => A.mem X = ⊤) (fun Y => D.mem Y = ⊤) := by
  have A₀ : A.mem 0 = ⊤ := top_unique ((h.left ⊤ 0).2 (fun Y => F.orth_of_extOrth
    (fun {_} _ _ _ _ => ⟨0,Subsingleton.elim _ _⟩ : ExtOrth 0 Y) _))
  have D₀ : D.mem 0 = ⊤ := by
    apply top_unique
    apply (h.right ⊤ 0).2
    intro X
    apply F.orth_of_extOrth
    intro Z i q w he
    let r := he.splittingOfInjective
    exact ⟨r.s,r.s_g⟩
  have base {X Y : C} (hx : A.mem X = ⊤) (hy : D.mem Y = ⊤) : ExtOrth X Y :=
    (F.orth_top X Y).mp (by
      have hh := (h.left ⊤ X).mp hx.ge Y
      rw [hy,inf_idem] at hh
      exact hh)
  constructor
  · intro X
    refine ⟨fun hx Y hy => base hx hy,fun test => top_unique ((h.left ⊤ X).2 (fun Y => ?_))⟩
    let b := D.mem Y
    obtain ⟨V,i,p,hi,hp,hval,hout⟩ := F.cut_exists b Y
    have y : D.mem V = ⊤ := F.cut_mem D Y V b le_rfl ⟨p,i,hp,hi.trans hval.symm⟩ hout D₀
    rw [top_inf_eq]
    exact F.orth_right_of_cut i p hp (test V y)
  · intro Y
    refine ⟨fun hy X hx => base hx hy,fun test => top_unique ((h.right ⊤ Y).2 (fun X => ?_))⟩
    let b := A.mem X
    obtain ⟨V,i,p,hi,hp,hval,hout⟩ := F.cut_exists b X
    have x : A.mem V = ⊤ := F.cut_mem A X V b le_rfl ⟨p,i,hp,hi.trans hval.symm⟩ hout A₀
    rw [top_inf_eq]
    exact F.orth_left_of_cut i p hp (test V x)

end BooleanAction
end
end Cotorsion.Forcing
