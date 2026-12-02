import WvpCpc.GBC.CoherentEndAdjoint
import WvpCpc.GBC.CoherentEndEvaluation
import WvpCpc.GBC.CoherentEndCorner
import WvpCpc.GBC.CoherentEndSplit

namespace Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G X Y : Fields M} (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
local notation "S" => ring (h:=h) R G
local notation "Φ" => phi (h:=h) R G

include A rr in
theorem atVector_phi (B : RightModule h R Y) {u v : M} (mu : r u (Φ Y 0)) (mv : r v (G 0)) :
    D.atVector (Φ Y) u v=D.fromElement Y (h.value u v) :=
  (action_eq (D.rank_mem A rr mv) mu).trans (D.compose_from A rr B (mem_homs.1 mu) mv)

include D A rr in
theorem phi_orthogonal (B : RightModule h R X) (C : RightModule h R Y) {c d : Fin 2 → Set M}
    (orth : Orthogonal h c R X Y) : Orthogonal h d S (Φ X) (Φ Y) := by
  intro Z mZ j p E
  have m := (isModule_iff_rightModule h d S Z).1 mZ
  have E := (shortExact_iff h d).1 E
  let PY := phi_module A C
  let PX := phi_module A B
  let Q := D.fixed_module A rr m
  let FX := D.fixed_module A rr PX
  have fixedE := D.fixed_exact A rr PY m E
  let iY := D.fromCode_linear A rr C
  let iX := D.fromCode_linear A rr B
  obtain ⟨uY,pY,Yleft,Yright⟩ := D.eval_iso A rr C
  obtain ⟨uX,pX,Xleft,Xright⟩ := D.eval_iso A rr B
  have E' := exact_change_ends C Q FX B fixedE iY pX
    (fun x mx y my e => (Yleft x mx).symm.trans ((congrArg (h.value uY) e).trans (Yleft y my)))
    (fun y my => ⟨_,h.value_mem pY.func my,Yright y my⟩)
    (fun x mx y my e => (Xright x mx).symm.trans ((congrArg (h.value (D.fromCode X)) e).trans (Xright y my)))
    (fun x mx => ⟨_,h.value_mem iX.func mx,Xleft x mx⟩)
  obtain ⟨s,ls,sec⟩ := (hasSection_iff h c).1 (orth (D.fixed Z) ((isModule_iff_rightModule h c R _).2 Q) _ _ ((shortExact_iff h c).2 E'))
  obtain ⟨f,lf,ret⟩ := retraction_of_section C Q B E' ls sec
  obtain ⟨t,lt,et⟩ := D.lift_to_phi A rr m C lf
  apply (hasSection_iff h d).2
  apply E.section_of_retraction PY m PX lt
  intro u mu
  have U : Linear h (R 0) G Y u := mem_homs.1 mu
  have mj := h.value_mem E.left.func mu
  apply h.function_ext (mem_homs.1 (h.value_mem lt.func mj)).func U.func
  intro v mv
  have my := h.value_mem U.func mv
  have base := D.from_mem A rr C my
  have e : D.atVector Z (h.value j u) v=h.value j (D.fromElement Y (h.value u v)) :=
    (E.left.map_smul _ (D.rank_mem A rr mv) _ mu).symm.trans (congrArg (h.value j) (D.atVector_phi A rr C mu mv))
  have eq : h.value (h.compose (D.fromCode Y) (D.fixedMap (Φ Y) j)) (h.value u v)=h.value j (D.fromElement Y (h.value u v)) :=
    (h.compose_value iY.func my).trans ((congrArg (h.value (D.fixedMap (Φ Y) j)) (D.fromCode_value my)).trans (D.fixedMap_value base))
  exact (et _ mj v mv).trans ((congrArg (h.value f) (e.trans eq.symm)).trans (ret _ my))

end
end Cotorsion.GBC.InternalModule.CoherentEnd.FreeSummand
