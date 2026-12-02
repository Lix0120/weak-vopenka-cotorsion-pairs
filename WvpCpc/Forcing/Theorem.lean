import WvpCpc.Forcing.DenseProjectives
import WvpCpc.Forcing.OppositeRing
import WvpCpc.Forcing.ClassNames
import WvpCpc.GabrielPopescu
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace Cotorsion.Forcing
open CategoryTheory CategoryTheory.Limits Opposite
universe u
noncomputable section
variable {P : Type u} [Preorder P]
attribute [local instance] Types.instFunLike Types.instConcreteCategory

local instance : (denseTopology P).PreservesSheafification (forget AddCommGrp.{u}) :=
  GrothendieckTopology.instPreservesSheafification _ _

variable (R : Sheaf (denseTopology P) RingCat.{u})

local instance eval_additive (p : P) : (SheafOfModules.evaluation.{u} R (op p)).Additive :=
  inferInstanceAs ((SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.val (op p)).Additive)

theorem exact_at_condition (S : ShortComplex (SheafOfModules.{u} R)) (hS : S.ShortExact) (p : P) :
    (S.map (SheafOfModules.evaluation R (op p))).ShortExact := by
  let L := SheafOfModules.evaluation.{u} R (op p)
  letI : L.PreservesEpimorphisms := ⟨fun {X Y} f _ =>
    (ModuleCat.epi_iff_surjective _).2 (sections_surjective R f p)⟩
  letI : L.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels L
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  exact hS.map L

/-- The two completeness sequences with their short exactness at each condition. -/
def ForcedComplete (A D : SheafOfModules.{u} R → RegularOpen P) : Prop :=
  ∀ X : SheafOfModules.{u} R,
    (∃ (K E : SheafOfModules R) (j : K ⟶ E) (g : E ⟶ X) (w : j ≫ g = 0),
      D K = ⊤ ∧ A E = ⊤ ∧ ∀ p : P,
        ((ShortComplex.mk j g w).map (SheafOfModules.evaluation R (op p))).ShortExact) ∧
    (∃ (E Q : SheafOfModules R) (j : X ⟶ E) (g : E ⟶ Q) (w : j ≫ g = 0),
      D E = ⊤ ∧ A Q = ⊤ ∧ ∀ p : P,
        ((ShortComplex.mk j g w).map (SheafOfModules.evaluation R (op p))).ShortExact)

/-- Boolean-valued sheaf interpretation of CPC for each forcing condition and all right modules. -/
def ForcesCPC (P : Type u) [Preorder P] : Prop :=
  ∀ (p : P) (T : Sheaf (denseTopology (Set.Iic p)) RingCat.{u})
    (A D : SheafOfModules.{u} (oppositeRing T) → RegularOpen (Set.Iic p)),
      (DenseModule.action (oppositeRing T)).Orthogonals A D →
        ForcedComplete (oppositeRing T) A D

theorem forced_complete (hcpc : CPC.{u,u}) (A D : SheafOfModules.{u} R → RegularOpen P)
    (h : (DenseModule.action R).Orthogonals A D) : ForcedComplete R A D := by
  letI : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := sheaf_grothendieck _ R
  letI : EnoughProjectives (SheafOfModules.{u} R) := enoughProjectives R
  have hAD := h.external
  have H := theorem_4_1.mp hcpc (SheafOfModules.{u} R) _ _ hAD hAD.generating_of_enoughProjectives
  intro M
  obtain ⟨⟨K,E,j,g,w,hK,hE,hs⟩,⟨E',Q,j',g',w',hE',hQ,hs'⟩⟩ := H M
  exact ⟨⟨K,E,j,g,w,hK,hE,exact_at_condition R _ hs⟩,
    ⟨E',Q,j',g',w',hE',hQ,exact_at_condition R _ hs'⟩⟩

/-- The forcing assertion of Theorem 4.1 in the Boolean-valued sheaf semantics. -/
theorem theorem_4_1_forcing (hcpc : CPC.{u,u}) (P : Type u) [Preorder P] : ForcesCPC P :=
  fun _ T A D h => forced_complete (oppositeRing T) hcpc A D h

end
end Cotorsion.Forcing
