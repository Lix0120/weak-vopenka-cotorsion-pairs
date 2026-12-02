import WvpCpc.GBC.ComplexMaterialExact
import WvpCpc.GBC.Approximations

namespace Cotorsion.GBC.MaterialModuleCat
open CategoryTheory InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable [abel : Abelian (MaterialModuleCat h R)] (A : RingAxioms h R) (C : Fin 2 → Set M)

private theorem homologyOfAbelian (D : Type*) [cat : Category D] [Abelian D] (z : Limits.HasZeroMorphisms D) :
    @CategoryWithHomology D cat z := by
  have H := categoryWithHomology_of_abelian (C:=D)
  exact Eq.mp (congrArg (fun k=>@CategoryWithHomology D cat k) (Subsingleton.elim _ z)) H

private theorem balancedOfAbelian (D : Type*) [Category D] [Abelian D] : Balanced D := inferInstance

include abel in
theorem exists_shortExact {X Y Z : MaterialModuleCat h R} {j p : M} (E : ExactSequence h (R 0) X.fields Y.fields Z.fields j p) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (w : f ≫ g=0), f.1=j ∧ g.1=p ∧ (ShortComplex.mk f g w).ShortExact := by
  letI : CategoryWithHomology (MaterialModuleCat h R) := homologyOfAbelian _ _
  let f : X ⟶ Y := ⟨j,mem_homs.2 E.left⟩
  let g : Y ⟶ Z := ⟨p,mem_homs.2 E.right⟩
  let w := zero_of_material f g E
  exact ⟨f,g,w,rfl,rfl,shortExact_of_material (ShortComplex.mk f g w) E⟩

include abel A in
theorem extOrth_iff_internal (X Y : MaterialModuleCat h R) : ExtOrth X Y ↔ Orthogonal h C R X.fields Y.fields := by
  constructor
  · intro ext Z mZ j p E
    let mz := (isModule_iff_rightModule h C R Z).1 mZ
    let L : MaterialModuleCat h R := ⟨Z,mz⟩
    obtain ⟨f,g,w,_,ep,hex⟩ := exists_shortExact (X:=Y) (Y:=L) (Z:=X) ((shortExact_iff h C).1 E)
    obtain ⟨s,es⟩ := ext f g w hex
    apply (hasSection_iff h C).2
    refine ⟨s.1,linear s,fun x mx => ?_⟩
    rw [← ep]
    exact (h.compose_value (linear s).func mx).symm.trans ((congrArg (fun t : X ⟶ X => h.value t.1 x) es).trans (h.identity_value mx))
  · intro ext Z f g w hex
    letI : Balanced (MaterialModuleCat h R) := balancedOfAbelian _
    let E := material_of_shortExact A (ShortComplex.mk f g w) hex
    obtain ⟨s,ls,es⟩ := (hasSection_iff h C).1 (ext Z.fields ((isModule_iff_rightModule h C R _).2 Z.module) _ _ ((shortExact_iff h C).2 E))
    refine ⟨⟨s,mem_homs.2 ls⟩,hom_ext (fun x mx=>(h.compose_value ls.func mx).trans ((es x mx).trans (h.identity_value mx).symm))⟩

def codedClass (D : Set M) (X : MaterialModuleCat h R) := code h X.fields ∈ D

include abel A in
theorem complete_of_cpc (cpc : SatisfiesCPC r classes) (hc : ∀ i, C i∈classes)
    (pair : IsCotorsionPair (codedClass (h:=h) (R:=R) (C 0)) (codedClass (C 1))) :
    IsComplete (codedClass (h:=h) (R:=R) (C 0)) (codedClass (C 1)) := by
  have raw : IsPair h C R := by
    constructor
    · intro X mX
      let U : MaterialModuleCat h R := ⟨X,(isModule_iff_rightModule h C R X).1 mX⟩
      apply (pair.left_iff U).trans
      constructor
      · intro q Y mY hy
        let V : MaterialModuleCat h R := ⟨Y,(isModule_iff_rightModule h C R _).1 mY⟩
        exact (extOrth_iff_internal A C U V).1 (q V hy)
      · exact fun q Y hy => (extOrth_iff_internal A C U Y).2 (q Y.fields ((isModule_iff_rightModule h C R _).2 Y.module) hy)
    · intro Y mY
      let V : MaterialModuleCat h R := ⟨Y,(isModule_iff_rightModule h C R Y).1 mY⟩
      apply (pair.right_iff V).trans
      constructor
      · intro q X mX hx
        let U : MaterialModuleCat h R := ⟨X,(isModule_iff_rightModule h C R _).1 mX⟩
        exact (extOrth_iff_internal A C U V).1 (q U hx)
      · exact fun q X hx => (extOrth_iff_internal A C X V).2 (q X.fields ((isModule_iff_rightModule h C R _).2 X.module) hx)
  intro X
  obtain ⟨pre,env⟩ := (satisfiesCPC_internal_iff h).1 cpc C hc R A raw _ ((isModule_iff_rightModule h C R _).2 X.module)
  constructor
  · obtain ⟨Y,Z,mY,mZ,hY,hZ,j,p,E⟩ := pre
    let V : MaterialModuleCat h R := ⟨Y,(isModule_iff_rightModule h C R _).1 mY⟩
    let W : MaterialModuleCat h R := ⟨Z,(isModule_iff_rightModule h C R _).1 mZ⟩
    obtain ⟨f,g,w,_,_,seq⟩ := exists_shortExact (X:=V) (Y:=W) (Z:=X) ((shortExact_iff h C).1 E)
    exact ⟨V,W,f,g,w,hY,hZ,seq⟩
  · obtain ⟨Y,Z,mY,mZ,hY,hZ,j,p,E⟩ := env
    let V : MaterialModuleCat h R := ⟨Y,(isModule_iff_rightModule h C R _).1 mY⟩
    let W : MaterialModuleCat h R := ⟨Z,(isModule_iff_rightModule h C R _).1 mZ⟩
    obtain ⟨f,g,w,_,_,seq⟩ := exists_shortExact (X:=X) (Y:=V) (Z:=W) ((shortExact_iff h C).1 E)
    exact ⟨V,W,f,g,w,hY,hZ,seq⟩

end
end Cotorsion.GBC.MaterialModuleCat
