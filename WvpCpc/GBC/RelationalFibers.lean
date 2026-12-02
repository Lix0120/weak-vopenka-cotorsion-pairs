import WvpCpc.GBC.RelationalChartAt
import WvpCpc.GBC.PresentationFibers

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule BoundedGraph InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M} (P : T.ChartAt κ)
noncomputable section
local notation "k" => TwoElementRing.coefficients N
abbrev sourceModule := (Presheaf.injections L P.H).linearization P.C
abbrev LiftAt (E : Fields M) (q U x : M) := P.presentation.LiftAt k E q U x

theorem identityArrow_class : h.ClassMap P.identityArrow :=
  (P.rep_class.pair h (P.rep_class.pair h ((P.rep_class.comp h h.classMap_first).comp h h.classMap_identity))).comp h (Basis.ofArrow_class h)

theorem restriction_self {U : M} (mu : r U P.stages) : P.restrictionArrow U U=P.identityArrow U :=
  congrArg (fun f => Basis.ofArrow h (tag h (P.rep U) (P.rep U) f)) (P.spec mu).left

theorem restriction_mul_identity {U V : M} (mu : r U P.stages) (mv : r V P.stages) (uv : SubsetOf r U V) :
    P.C.monoid.mul (P.restrictionArrow U V) (P.identityArrow U)=P.restrictionArrow U V := by
  change Basis.mul h (Basis.ofArrow h (tag h (P.rep U) (P.rep V) (P.res U V)))
    (Basis.ofArrow h (tag h (P.rep U) (P.rep U) (h.identity (h.first (P.rep U)))))=_
  rw [Basis.mul_arrows,if_pos (by simp)]
  simp only [BoundedGraph.comp,source_tag,target_tag,arrow_tag]
  exact congrArg (fun f => Basis.ofArrow h (tag h (P.rep U) (P.rep V) f)) (Model.identity_compose_values (h:=h) (P.res_hom mu mv uv).func)

theorem identity_mul_identity {U : M} (mu : r U P.stages) : P.C.monoid.mul (P.identityArrow U) (P.identityArrow U)=P.identityArrow U := by
  simpa only [P.restriction_self mu] using P.restriction_mul_identity mu mu (fun _ m => m)

theorem restriction_mul {U V W : M} (mu : r U P.stages) (mv : r V P.stages) (mw : r W P.stages) (uv : SubsetOf r U V) (vw : SubsetOf r V W) :
    P.C.monoid.mul (P.restrictionArrow V W) (P.restrictionArrow U V)=P.restrictionArrow U W := by
  change Basis.mul h (Basis.ofArrow h (tag h (P.rep V) (P.rep W) (P.res V W)))
    (Basis.ofArrow h (tag h (P.rep U) (P.rep V) (P.res U V)))=_
  rw [Basis.mul_arrows,if_pos (by simp)]
  simp only [BoundedGraph.comp,source_tag,target_tag,arrow_tag]
  exact congrArg (fun f => Basis.ofArrow h (tag h (P.rep U) (P.rep W) f)) (P.res_comp mu mv mw uv vw)

variable {E K : Fields M} {j q : M}
variable (mE : RightModule h P.C.algebra.fields E)
variable (seq : ExactSequence h (P.C.algebra.fields 0) K E P.sourceModule.fields j q)
include mE seq

theorem exists_origins : ∃ o : M → M, h.ClassMap o ∧ ∀ U, r U P.stages → P.LiftAt E q U (o U) :=
  P.presentation.exists_origins k P.sourceModule P.C.algebra mE seq P.identityArrow_class (fun _ m => P.identity_mul_identity m)

theorem restrict_lift {U V x : M} (mu : r U P.stages) (mv : r V P.stages) (uv : SubsetOf r U V)
    (mx : P.LiftAt E q V x) : P.LiftAt E q U (P.restrictVector (X:=E) (P.restrictionArrow U V) x) :=
  P.presentation.liftAt_restrict k P.sourceModule P.C.algebra mE seq mu mv uv (P.restriction_mul_identity mu mv uv) mx

/-- The ground-model section of q given by a compatible family of lifts of the inclusions. -/
theorem section_of_lifts {w : M} (fw : IsFunction r P.stages (E 0) w)
    (lift : ∀ U, r U P.stages → P.LiftAt E q U (h.value w U))
    (compat : ∀ U, r U P.stages → ∀ V, r V P.stages → SubsetOf r U V →
      P.restrictVector (X:=E) (P.restrictionArrow U V) (h.value w V)=h.value w U) :
    ∃ f, Linear h (P.C.algebra.fields 0) P.sourceModule.fields E f ∧
      ∀ x, r x (P.sourceModule.fields 0) → h.value q (h.value f x)=x :=
  P.presentation.section_of_lifts N P.sourceModule P.C.algebra mE seq.right
    ⟨fw,fun U m => (lift U m).2.1,compat⟩ (fun U m => (lift U m).2.2)

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
