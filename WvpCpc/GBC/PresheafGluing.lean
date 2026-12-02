import WvpCpc.GBC.GlueGraphMaps
import WvpCpc.GBC.PresheafSummands

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson ReverseGraphSystem
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S A : M} (D : Charts (h:=h) H I S)
noncomputable section

/-- A family in Fᵢ on the tail of A, with the arrows between the chosen representatives. -/
structure PresheafSection (T : ReverseGraphSystem h) (X i A : M) (w : M → M) : Prop where
  mem : ∀ U, Tail (h:=h) H I A U → r (w U) (T.presheaf X i (D.rep U))
  restrict : ∀ U, Tail (h:=h) H I A U → ∀ V, Tail (h:=h) H I A V → SubsetOf r U V →
    restrictElement h (D.factor V (D.inc U)) (w V) = w U

/-- A compatible family of basis generators on a tail gives its unique element of Fᵢ(H). -/
theorem glue_presheaf (Q : TailCover (h:=h) H I A) (ha : r A (smallSubsets h H I)) (gH : IsGraph r H)
    (T : ReverseGraphSystem h) {X i : M} (oi : OrdinalIn r i) {w : M → M} (cw : h.ClassMap w) (Z : D.PresheafSection T X i A w) :
    ∃! z, r z (T.presheaf X i H) ∧ ∀ U, Tail (h:=h) H I A U → restrictElement h (D.inc U) z=w U := by
  have aa : Tail (h:=h) H I A A := ⟨ha,fun _ m => m⟩
  let base := w A
  let Y := T.targetOf X i base
  have mb := Z.mem A aa
  have gY : IsGraph r Y := T.target_graph oi mb
  let y (U : M) := underlyingMap h (w U)
  have common (U : M) (hu : Tail (h:=h) H I A U) :
      T.targetOf X i (w U)=Y ∧ h.first (w U)=h.first base ∧ ∀ f, inSummand h base f=inSummand h (w U) f := by
    let a := D.factor U (D.inc A)
    have res := Z.restrict A aa U hu hu.2
    have laws := (T.summand_laws (Z.mem _ hu)).2 a
    exact ⟨laws.2.1.symm.trans (congrArg (T.targetOf X i) res),
      laws.2.2.1.symm.trans (congrArg h.first res),fun f => (congrArg (fun t => inSummand h t f) res).symm.trans (laws.2.2.2 f).1⟩
  have valid (U : M) (hu : Tail (h:=h) H I A U) : IsGraphHom r (D.rep U) Y (y U) :=
    (common U hu).1 ▸ T.underlying_hom (Z.mem _ hu)
  have compatible (U : M) (hu : Tail (h:=h) H I A U) (V : M) (hv : Tail (h:=h) H I A V) (uv : SubsetOf r U V) :
      h.compose (D.factor V (D.inc U)) (y V)=y U :=
    ((T.summand_laws (Z.mem _ hv)).2 _).1.symm.trans (congrArg (underlyingMap h) (Z.restrict _ hu _ hv uv))
  obtain ⟨f,⟨gf,rf⟩,unique⟩ := D.glue_maps Q gH gY (cw.comp h (underlyingMap_class h)) valid compatible
  have inj (b : h.first base≠h.emptySet) : Injection h (h.first H) (h.first Y) f := by
    apply D.injective_of_local Q gf
    intro U hu
    rw [rf U hu]
    have c := common U hu
    have localInj := T.underlying_inj (Z.mem U hu) (fun e => b (c.2.1.symm.trans e))
    exact c.1 ▸ localInj
  refine ⟨inSummand h base f,⟨T.inSummand_mem mb gf inj,?_⟩,?_⟩
  · intro U hu
    have e := ((T.summand_laws mb).2 (D.inc U)).2.2.2 f
    exact e.2.trans ((congrArg (inSummand h base) (rf U hu)).trans (((common U hu).2.2 _).trans (T.summand_laws (Z.mem _ hu)).1))
  · rintro z ⟨mz,rz⟩
    have laws := (T.summand_laws mz).2 (D.inc A)
    have target : T.targetOf X i z=Y := laws.2.1.symm.trans (congrArg (T.targetOf X i) (rz A aa))
    have mapEq := unique (underlyingMap h z) ⟨target ▸ T.underlying_hom mz,fun U hu =>
      ((T.summand_laws mz).2 (D.inc U)).1.symm.trans (congrArg (underlyingMap h) (rz U hu))⟩
    exact (T.summand_laws mz).1.symm.trans ((congrArg (inSummand h z) mapEq).trans
      ((laws.2.2.2 f).1.symm.trans (congrArg (fun t => inSummand h t f) (rz A aa))))

/-- Gluing for an internal set-coded family on every tail of [vertices H]^{≤κ}. -/
theorem glue_presheaf_code (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
    (hi : ∃ x, r x I) (ha : r A (smallSubsets h H I)) (gH : IsGraph r H) (T : ReverseGraphSystem h)
    {X i w : M} (oi : OrdinalIn r i) (Z : D.PresheafSection T X i A (h.value w)) :
    ∃! z, r z (T.presheaf X i H) ∧ ∀ U, Tail (h:=h) H I A U → restrictElement h (D.inc U) z=h.value w U :=
  D.glue_presheaf (tailCover N ip hi ha).some ha gH T oi ((h.classMap_const w).apply h h.classMap_id) Z

/-- Restriction of one global element gives its section on every tail. -/
theorem presheaf_to_section (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) (T : ReverseGraphSystem h)
    {X i z : M} (oi : OrdinalIn r i) (mz : r z (T.presheaf X i H)) :
    D.PresheafSection T X i A (fun U => restrictElement h (D.inc U) z) := by
  refine ⟨fun U hu => T.restrictElement_mem oi (D.rep_graph sub hu.1) (D.inc_inj sub gH hu.1) mz,?_⟩
  intro U hu V hv uv
  have ran : SubsetOf r (h.range (D.inc U)) V := (D.chart U hu.1).range_eq.symm ▸ uv
  have f := D.factor_inj sub (D.rep_graph sub hu.1) hv.1 (D.inc_inj sub gH hu.1) ran
  exact (T.restrictElement_comp ((mem_graphInjections h).1 f).2.func ((mem_graphInjections h).1 (D.inc_inj sub gH hv.1)).2.func mz).trans
    (congrArg (fun t => restrictElement h t z) (D.factor_expand hv.1 (D.inc_inj sub gH hu.1) ran))

end
end Cotorsion.GBC.BoundedGraph.Charts
