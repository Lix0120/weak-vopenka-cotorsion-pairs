import WvpCpc.GBC.ComplexMaterialExact

namespace Cotorsion.GBC.MaterialModuleCat
open CategoryTheory CategoryTheory.Limits InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} (A : RingAxioms h R) {X Y : MaterialModuleCat h R}
noncomputable section

private def ker (f : X ⟶ Y) : MaterialModuleCat h R :=
  ⟨InternalModule.kernel h R X.fields Y.fields f.1,kernel_module h A X.module Y.module (linear f)⟩

private def incl (f : X ⟶ Y) : ker A f ⟶ X :=
  ⟨_,mem_homs.2 (kernel_closed h X.module Y.module (linear f)).inclusion⟩

private theorem incl_value (f : X ⟶ Y) {x : M} (mx : r x ((ker A f).fields 0)) :
    h.value (incl A f).1 x=x := h.identity_value mx

private theorem incl_zero (f : X ⟶ Y) : incl A f ≫ f=0 := by
  apply hom_ext
  intro x mx
  exact (h.compose_value (linear (incl A f)).func mx).trans
    ((congrArg (h.value f.1) (incl_value A f mx)).trans (((mem_kernelCarrier h).1 mx).2.trans (zero_val mx).symm))

include A in
theorem hasKernels : HasKernels (MaterialModuleCat h R) where
  has_limit f := by
    let j := incl A f
    let s := ShortComplex.mk j f (incl_zero A f)
    refine ⟨⟨KernelFork.ofι j (incl_zero A f),kernel_of_range s ⟨(linear j).func,?_⟩ ?_⟩⟩
    · intro x mx y my e
      exact (incl_value A f mx).symm.trans (e.trans (incl_value A f my))
    · intro x mx e
      have m := (mem_kernelCarrier h).2 ⟨mx,e⟩
      exact ⟨x,m,incl_value A f m⟩

private theorem quotient_zero {S : M} (f : X ⟶ Y) {Z : MaterialModuleCat h R} (q : Y ⟶ Z)
    (cl : Closed (h:=h) S R Y.fields) (Q : QuotientModule (h:=h) R Y.fields S Z.fields q.1)
    (im : ∀ y, r y S ↔ ∃ x, r x (X.fields 0) ∧ h.value f.1 x=y) : f ≫ q = 0 := by
  apply hom_ext
  intro x mx
  exact (h.compose_value (linear f).func mx).trans
    (((Q.kernel Y.module cl (h.value_mem (linear f).func mx)).2 ((im _).2 ⟨x,mx,rfl⟩)).trans (zero_val mx).symm)

private def cokernelOfQuotient {S : M} (f : X ⟶ Y) {Z : MaterialModuleCat h R} (q : Y ⟶ Z)
    (cl : Closed (h:=h) S R Y.fields) (Q : QuotientModule (h:=h) R Y.fields S Z.fields q.1)
    (im : ∀ y, r y S ↔ ∃ x, r x (X.fields 0) ∧ h.value f.1 x=y) :
    IsColimit (CokernelCofork.ofπ q (quotient_zero f q cl Q im)) := by
  letI : Epi q := epi_of_surjective q ⟨Q.linear.func,Q.onto⟩
  apply CokernelCofork.IsColimit.ofπ'
  intro V k wk
  have kill (y : M) (my : r y S) : h.value k.1 y=V.fields 1 := by
    obtain ⟨x,mx,rfl⟩ := (im y).1 my
    exact (h.compose_value (linear f).func mx).symm.trans
      ((congrArg (fun t : X ⟶ V => h.value t.1 x) wk).trans (zero_val mx))
  let lifts := Q.desc Y.module cl V.module (linear k) kill
  let d : Z ⟶ V := ⟨lifts.choose,mem_homs.2 lifts.choose_spec.1.1⟩
  exact ⟨d,hom_ext (fun x mx => (h.compose_value Q.linear.func mx).trans (lifts.choose_spec.1.2 x mx))⟩

include A in
theorem hasCokernels : HasCokernels (MaterialModuleCat h R) where
  has_colimit {X Y} f := by
    let cl := range_closed f
    obtain ⟨Z,q,Q⟩ := cl.quotient_exists A Y.module
    let V : MaterialModuleCat h R := ⟨Z,Q.module⟩
    let p : Y ⟶ V := ⟨q,mem_homs.2 Q.linear⟩
    exact ⟨⟨_,cokernelOfQuotient f p cl Q (fun _ => h.mem_image)⟩⟩

include A in
theorem normalMonoCategory : IsNormalMonoCategory (MaterialModuleCat h R) where
  normalMonoOfMono {X Y} f mono := by
    let cl := range_closed f
    obtain ⟨Z,q,Q⟩ := cl.quotient_exists A Y.module
    let V : MaterialModuleCat h R := ⟨Z,Q.module⟩
    let p : Y ⟶ V := ⟨q,mem_homs.2 Q.linear⟩
    have e := quotient_zero f p cl Q (fun _ => h.mem_image)
    let s := ShortComplex.mk f p e
    exact ⟨⟨V,p,e,kernel_of_range s ((mono_iff_injective A f).1 mono)
      (fun x mx eqn => h.mem_image.1 ((Q.kernel Y.module cl mx).1 eqn))⟩⟩

include A in
theorem normalEpiCategory : IsNormalEpiCategory (MaterialModuleCat h R) where
  normalEpiOfEpi {X Y} f epi := by
    let cl := kernel_closed h X.module Y.module (linear f)
    let j := incl A f
    let Q := (linear f).quotientByKernel X.module Y.module ((epi_iff_surjective A f).1 epi).onto
    have im (y : M) : r y (kernelCarrier h (X.fields 0) (Y.fields 1) f.1) ↔
        ∃ x, r x ((ker A f).fields 0) ∧ h.value j.1 x=y := by
      refine ⟨fun my => ⟨y,my,incl_value A f my⟩,?_⟩
      rintro ⟨x,mx,e⟩
      exact ((incl_value A f mx).symm.trans e) ▸ mx
    exact ⟨⟨_,j,_,cokernelOfQuotient j f cl Q im⟩⟩

end
end Cotorsion.GBC.MaterialModuleCat
