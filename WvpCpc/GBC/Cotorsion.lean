import WvpCpc.GBC.Extensions

namespace Cotorsion.GBC
open CategoryTheory InverseSystem.Material
universe u
noncomputable section

namespace ModuleCode
variable (S : Type u) [Ring S] [ScalarCarrier S]

structure IsPair (A B : Set ZFSet.{u}) : Prop where
  left_iff : ∀ X : ModuleCode.{u}, IsModule S X → (X.code ∈ A ↔
    ∀ Y : ModuleCode.{u}, IsModule S Y → Y.code ∈ B → Orthogonal S X Y)
  right_iff : ∀ Y : ModuleCode.{u}, IsModule S Y → (Y.code ∈ B ↔
    ∀ X : ModuleCode.{u}, IsModule S X → X.code ∈ A → Orthogonal S X Y)

def Complete (A B : Set ZFSet.{u}) : Prop :=
  ∀ X : ModuleCode.{u}, IsModule S X →
    (∃ K P : ModuleCode.{u}, IsModule S K ∧ IsModule S P ∧ K.code ∈ B ∧ P.code ∈ A ∧
      ∃ j p, ShortExact (ScalarCarrier.carrier S) K P X j p) ∧
    (∃ Y Q : ModuleCode.{u}, IsModule S Y ∧ IsModule S Q ∧ Y.code ∈ B ∧ Q.code ∈ A ∧
      ∃ j p, ShortExact (ScalarCarrier.carrier S) X Y Q j p)

def objectClass (D : Set ZFSet.{u}) (M : ModuleCat.{u} S) : Prop := (canonical M).code ∈ D

def materialClass (D : ModuleCat.{u} S → Prop) : Set ZFSet.{u} :=
  {z | ∃ (X : ModuleCode.{u}) (M : ModuleCat.{u} S), X.code = z ∧ Nonempty (X.Presentation M) ∧ D M}

variable {S} {A B : Set ZFSet.{u}}
namespace IsPair
variable (h : IsPair S A B)
include h

theorem left_presentation {X : ModuleCode.{u}} {M : ModuleCat.{u} S} (P : X.Presentation M) :
    X.code ∈ A ↔ objectClass S A M := by
  rw [objectClass,h.left_iff _ ⟨_,⟨P⟩⟩,h.left_iff _ ⟨_,⟨canonicalPresentation M⟩⟩]
  constructor <;> intro H Y ⟨N,⟨Q⟩⟩ hY
  · exact ((canonicalPresentation M).orthogonal_iff Q).2 ((P.orthogonal_iff Q).1 (H Y ⟨_,⟨Q⟩⟩ hY))
  · exact (P.orthogonal_iff Q).2 (((canonicalPresentation M).orthogonal_iff Q).1 (H Y ⟨_,⟨Q⟩⟩ hY))

theorem right_presentation {Y : ModuleCode.{u}} {N : ModuleCat.{u} S} (Q : Y.Presentation N) :
    Y.code ∈ B ↔ objectClass S B N := by
  rw [objectClass,h.right_iff _ ⟨_,⟨Q⟩⟩,h.right_iff _ ⟨_,⟨canonicalPresentation N⟩⟩]
  constructor <;> intro H X ⟨M,⟨P⟩⟩ hX
  · exact (P.orthogonal_iff (canonicalPresentation N)).2 ((P.orthogonal_iff Q).1 (H X ⟨_,⟨P⟩⟩ hX))
  · exact (P.orthogonal_iff Q).2 ((P.orthogonal_iff (canonicalPresentation N)).1 (H X ⟨_,⟨P⟩⟩ hX))

theorem objectClass_pair : IsCotorsionPair (objectClass S A) (objectClass S B) where
  left_iff M := by
    rw [objectClass,h.left_iff _ ⟨_,⟨canonicalPresentation M⟩⟩]
    constructor
    · intro H N hN
      exact ((canonicalPresentation M).orthogonal_iff (canonicalPresentation N)).1 (H _ ⟨_,⟨canonicalPresentation N⟩⟩ hN)
    · intro H Y ⟨N,⟨Q⟩⟩ hY
      exact ((canonicalPresentation M).orthogonal_iff Q).2 (H N ((h.right_presentation Q).1 hY))
  right_iff N := by
    rw [objectClass,h.right_iff _ ⟨_,⟨canonicalPresentation N⟩⟩]
    constructor
    · intro H M hM
      exact ((canonicalPresentation M).orthogonal_iff (canonicalPresentation N)).1 (H _ ⟨_,⟨canonicalPresentation M⟩⟩ hM)
    · intro H X ⟨M,⟨P⟩⟩ hX
      exact (P.orthogonal_iff (canonicalPresentation N)).2 (H M ((h.left_presentation P).1 hX))

theorem complete_iff : Complete S A B ↔ IsComplete (objectClass S A) (objectClass S B) := by
  constructor
  · intro H M
    let X := canonicalPresentation M
    obtain ⟨⟨K,P,⟨K',⟨U⟩⟩,⟨P',⟨V⟩⟩,hK,hP,j,p,he⟩,⟨Y,Q,⟨Y',⟨W⟩⟩,⟨Q',⟨T⟩⟩,hY,hQ,i,q,hi⟩⟩ := H _ ⟨_,⟨X⟩⟩
    obtain ⟨j',rfl⟩ := U.encode_surjective V he.1
    obtain ⟨p',rfl⟩ := V.encode_surjective X he.2.1
    obtain ⟨i',rfl⟩ := X.encode_surjective W hi.1
    obtain ⟨q',rfl⟩ := W.encode_surjective T hi.2.1
    obtain ⟨w,h₁⟩ := (U.shortExact_iff V X _ _).1 he
    obtain ⟨v,h₂⟩ := (X.shortExact_iff W T _ _).1 hi
    exact ⟨⟨K',P',j',p',w,(h.right_presentation U).1 hK,(h.left_presentation V).1 hP,h₁⟩,
      ⟨Y',Q',i',q',v,(h.right_presentation W).1 hY,(h.left_presentation T).1 hQ,h₂⟩⟩
  · intro H X ⟨M,⟨T⟩⟩
    obtain ⟨⟨K,P,j,p,w,hK,hP,h₁⟩,⟨Y,Q,i,q,v,hY,hQ,h₂⟩⟩ := H M
    let U := canonicalPresentation K
    let V := canonicalPresentation P
    let W := canonicalPresentation Y
    let D := canonicalPresentation Q
    exact ⟨⟨_,_,⟨_,⟨U⟩⟩,⟨_,⟨V⟩⟩,hK,hP,_,_,(U.shortExact_iff V T j p).2 ⟨w,h₁⟩⟩,
      ⟨_,_,⟨_,⟨W⟩⟩,⟨_,⟨D⟩⟩,hY,hQ,_,_,(T.shortExact_iff W D i q).2 ⟨v,h₂⟩⟩⟩

end IsPair
variable {C D : ModuleCat.{u} S → Prop}

theorem materialClass_pair (h : IsCotorsionPair C D) : IsPair S (materialClass S C) (materialClass S D) where
  left_iff X hX := by
    constructor
    · rintro ⟨Y,M,e,⟨P⟩,hM⟩ Z _ ⟨W,N,d,⟨Q⟩,hN⟩
      obtain rfl := code_injective e
      obtain rfl := code_injective d
      exact (P.orthogonal_iff Q).2 ((h.left_iff _).1 hM _ hN)
    · intro H
      obtain ⟨M,⟨P⟩⟩ := hX
      refine ⟨X,M,rfl,⟨P⟩,(h.left_iff _).2 fun N hN => ?_⟩
      let Q := canonicalPresentation N
      intro E j p w hs
      exact (P.orthogonal_iff Q).1 (H _ ⟨_,⟨Q⟩⟩ ⟨_,_,rfl,⟨Q⟩,hN⟩) j p w hs
  right_iff Y hY := by
    constructor
    · rintro ⟨Z,N,e,⟨Q⟩,hN⟩ X _ ⟨W,M,d,⟨P⟩,hM⟩
      obtain rfl := code_injective e
      obtain rfl := code_injective d
      exact (P.orthogonal_iff Q).2 ((h.right_iff _).1 hN _ hM)
    · intro H
      obtain ⟨N,⟨Q⟩⟩ := hY
      refine ⟨Y,N,rfl,⟨Q⟩,(h.right_iff _).2 fun M hM => ?_⟩
      let P := canonicalPresentation M
      intro E j p w hs
      exact (P.orthogonal_iff Q).1 (H _ ⟨_,⟨P⟩⟩ ⟨_,_,rfl,⟨P⟩,hM⟩) j p w hs

theorem objectClass_materialClass (h : IsCotorsionPair C D) :
    objectClass S (materialClass S C) = C ∧ objectClass S (materialClass S D) = D := by
  refine ⟨funext fun M => propext ⟨?_,fun hM => ⟨_,M,rfl,⟨canonicalPresentation M⟩,hM⟩⟩,
    funext fun N => propext ⟨?_,fun hN => ⟨_,N,rfl,⟨canonicalPresentation N⟩,hN⟩⟩⟩
  · rintro ⟨X,M',e,⟨P⟩,hM'⟩
    obtain rfl := code_injective e
    refine (h.left_iff _).2 fun N hN => ?_
    let Q := canonicalPresentation N
    intro E j p w hs
    exact ((canonicalPresentation M).orthogonal_iff Q).1 ((P.orthogonal_iff Q).2 ((h.left_iff _).1 hM' _ hN)) j p w hs
  · rintro ⟨Y,N',e,⟨Q⟩,hN'⟩
    obtain rfl := code_injective e
    refine (h.right_iff _).2 fun M hM => ?_
    let P := canonicalPresentation M
    intro E j p w hs
    exact (P.orthogonal_iff (canonicalPresentation N)).1 ((P.orthogonal_iff Q).2 ((h.right_iff _).1 hN' _ hM)) j p w hs

end ModuleCode
open ModuleCode

/-- CPC for right modules over each ring, with class variables in the indicated class part of the material universe. -/
def PresentedCPC (classes : Set (Set ZFSet.{u})) : Prop :=
  ∀ (R : Type u) [Ring R], ∀ A ∈ classes, ∀ B ∈ classes, IsPair Rᵐᵒᵖ A B → Complete Rᵐᵒᵖ A B

theorem presentedCPC_of_cpc (classes : Set (Set ZFSet.{u})) (cpc : CPC.{u,u}) : PresentedCPC classes :=
  fun R _ _ _ _ _ h => h.complete_iff.2 (cpc R _ _ h.objectClass_pair)

theorem full_presentedCPC_iff : PresentedCPC (Set.univ : Set (Set ZFSet.{u})) ↔ CPC.{u,u} := by
  refine ⟨?_,presentedCPC_of_cpc _⟩
  intro H R _ A B h
  let C := materialClass Rᵐᵒᵖ A
  let D := materialClass Rᵐᵒᵖ B
  have hp := materialClass_pair h
  have hc := hp.complete_iff.1 (H R C trivial D trivial hp)
  obtain ⟨e,d⟩ := objectClass_materialClass h
  rwa [e,d] at hc

theorem cpc_iff_all_generated : CPC.{u,u} ↔
    ∀ A B : Set ZFSet.{u}, PresentedCPC (generatedClasses {A,B}) := by
  refine ⟨fun h _ _ => presentedCPC_of_cpc _ h,?_⟩
  intro h
  apply full_presentedCPC_iff.1
  intro R _ A _ B _
  exact h A B R A (parameters_in_generated {A,B} (by simp)) B (parameters_in_generated {A,B} (by simp))

end
end Cotorsion.GBC
