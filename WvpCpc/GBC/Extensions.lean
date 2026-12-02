import WvpCpc.GBC.Modules

namespace Cotorsion.GBC
open CategoryTheory InverseSystem.Material
universe u
noncomputable section

namespace SetPresentation
variable {X : ZFSet.{u}} {A : Type u} (P : SetPresentation X A)

theorem forall_mem (p : ZFSet.{u} → Prop) : (∀ a ∈ X, p a) ↔ ∀ a, p (P.val a) :=
  ⟨fun h a => h _ (P.val_mem a),fun h x hx => by obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx; exact h a⟩

theorem exists_mem (p : ZFSet.{u} → Prop) : (∃ a ∈ X, p a) ↔ ∃ a, p (P.val a) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx
    exact ⟨a,h⟩
  · exact fun ⟨a,h⟩ => ⟨_,P.val_mem a,h⟩

end SetPresentation

namespace ModuleCode

def ShortExact (s : ZFSet.{u}) (X Y Z : ModuleCode.{u}) (j p : ZFSet.{u}) : Prop :=
  IsLinear s X Y j ∧ IsLinear s Y Z p ∧
    (∀ x ∈ X.carrier, ∀ y ∈ X.carrier, app j x = app j y → x = y) ∧
    (∀ z ∈ Z.carrier, ∃ y ∈ Y.carrier, app p y = z) ∧
    ∀ y ∈ Y.carrier, app p y = Z.zero ↔ ∃ x ∈ X.carrier, app j x = y

def HasSection (s : ZFSet.{u}) (Y Z : ModuleCode.{u}) (p : ZFSet.{u}) : Prop :=
  ∃ f, IsLinear s Z Y f ∧ ∀ z ∈ Z.carrier, app p (app f z) = z

variable {S : Type u} [Ring S] [ScalarCarrier S]

/-- The material codes of all S-modules, allowing every material carrier and every presentation. -/
def IsModule (S : Type u) [Ring S] [ScalarCarrier S] (X : ModuleCode.{u}) : Prop :=
  ∃ M : ModuleCat.{u} S, Nonempty (X.Presentation M)

def Orthogonal (S : Type u) [Ring S] [ScalarCarrier S] (A B : ModuleCode.{u}) : Prop :=
  ∀ E : ModuleCode.{u}, IsModule S E → ∀ j p, ShortExact (ScalarCarrier.carrier S) B E A j p →
    HasSection (ScalarCarrier.carrier S) E A p

namespace Presentation
variable {X Y Z : ModuleCode.{u}} {K M N : ModuleCat.{u} S} (P : X.Presentation K) (Q : Y.Presentation M) (T : Z.Presentation N)

theorem shortExact_iff (j : K ⟶ M) (p : M ⟶ N) :
    ShortExact (ScalarCarrier.carrier S) X Y Z (P.encode Q j) (Q.encode T p) ↔
      ∃ w : j ≫ p = 0, (ShortComplex.mk j p w).ShortExact := by
  simp only [ShortExact,P.encode_linear Q,Q.encode_linear T,true_and,
    P.forall_mem,Q.forall_mem,T.forall_mem,P.exists_mem,Q.exists_mem,app_encode,← T.val_zero,
    P.val.injective.eq_iff,Q.val.injective.eq_iff,T.val.injective.eq_iff]
  constructor
  · rintro ⟨hinj,hsur,hker⟩
    have w : j ≫ p = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => (hker _).2 ⟨x,rfl⟩)
    refine ⟨w,ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective j).2 (fun _ _ e => hinj _ _ e))
      ((ModuleCat.epi_iff_surjective p).2 hsur)⟩
    exact (ShortComplex.moduleCat_exact_iff _).2 (fun y => (hker y).1)
  · rintro ⟨w,he⟩
    refine ⟨fun _ _ e => he.moduleCat_injective_f e,he.moduleCat_surjective_g,fun y => ⟨?_,?_⟩⟩
    · exact (ShortComplex.moduleCat_exact_iff _).1 he.exact y
    · rintro ⟨x,rfl⟩
      exact (ShortComplex.mk j p w).moduleCat_zero_apply x

theorem hasSection_iff (p : M ⟶ N) : HasSection (ScalarCarrier.carrier S) Y Z (Q.encode T p) ↔
    ∃ s : N ⟶ M, s ≫ p = 𝟙 N := by
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨s,rfl⟩ := T.encode_surjective Q hf
    refine ⟨s,ModuleCat.hom_ext (LinearMap.ext fun z => T.val.injective ?_)⟩
    simpa only [app_encode] using h (T.val z) (T.val_mem z)
  · rintro ⟨s,h⟩
    refine ⟨T.encode Q s,T.encode_linear Q s,(T.forall_mem _).2 fun z => ?_⟩
    simp only [app_encode]
    exact congrArg T.val (congrArg (fun g : N ⟶ N => g z) h)

include P Q in
theorem orthogonal_iff : Orthogonal S X Y ↔ ExtOrth K M := by
  constructor
  · intro h E j p w he
    let U := canonicalPresentation E
    exact (U.hasSection_iff P p).1 (h (canonical E) ⟨E,⟨U⟩⟩ (Q.encode U j) (U.encode P p)
      ((Q.shortExact_iff U P _ _).2 ⟨w,he⟩))
  · intro h E ⟨E',⟨U⟩⟩ j p he
    obtain ⟨j',rfl⟩ := Q.encode_surjective U he.1
    obtain ⟨p',rfl⟩ := U.encode_surjective P he.2.1
    obtain ⟨w,hS⟩ := (Q.shortExact_iff U P _ _).1 he
    exact (U.hasSection_iff P p').2 (h j' p' w hS)

end Presentation
end ModuleCode
end
end Cotorsion.GBC
