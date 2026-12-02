import WvpCpc.GBC.MaterialModuleCat
import WvpCpc.GBC.GraphCompleteTest
import WvpCpc.Transfer.CotorsionPair

namespace Cotorsion.GBC.MaterialModuleCat
open CategoryTheory CategoryTheory.Limits InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable (A : RingAxioms h R) (S : ShortComplex (MaterialModuleCat h R))

def IsMaterialExact := ExactSequence h (R 0) S.X₁.fields S.X₂.fields S.X₃.fields S.f.1 S.g.1

theorem zero_of_material {X Y Z : MaterialModuleCat h R} (j : X ⟶ Y) (p : Y ⟶ Z) (E : ExactSequence h (R 0) X.fields Y.fields Z.fields j.1 p.1) : j ≫ p=0 := by
  apply hom_ext
  intro x mx
  exact (h.compose_value (linear j).func mx).trans (((E.exact _ (h.value_mem E.left.func mx)).2 ⟨_,mx,rfl⟩).trans (zero_val (Y:=Z) mx).symm)

def kernel_of_range (inj : Wilson.Injection h (S.X₁.fields 0) (S.X₂.fields 0) S.f.1)
    (ker : ∀ x, r x (S.X₂.fields 0) → h.value S.g.1 x = S.X₃.fields 1 →
      ∃ y, r y (S.X₁.fields 0) ∧ h.value S.f.1 y=x) : IsLimit (KernelFork.ofι S.f S.zero) := by
  letI : Mono S.f := mono_of_injective S.f inj
  apply KernelFork.IsLimit.ofι'
  intro W k wk
  let lifts := Linear.factor_of_range W.module S.X₁.module (linear k) (linear S.f) inj (fun w mw =>
    ker _ (h.value_mem (linear k).func mw) ((h.compose_value (linear k).func mw).symm.trans ((congrArg (fun u : W ⟶ S.X₃=>h.value u.1 w) wk).trans (zero_val (Y:=S.X₃) mw))))
  exact ⟨⟨lifts.choose,mem_homs.2 lifts.choose_spec.1.1⟩,Subtype.ext lifts.choose_spec.1.2⟩

def kernel_of_material (E : IsMaterialExact S) : IsLimit (KernelFork.ofι S.f S.zero) :=
  kernel_of_range S ⟨E.left.func,E.injective⟩ (fun x mx => (E.exact x mx).1)

theorem shortExact_of_material [S.HasHomology] (E : IsMaterialExact S) : S.ShortExact :=
  ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel (kernel_of_material S E)) (mono_of_injective S.f ⟨E.left.func,E.injective⟩) (epi_of_surjective S.g ⟨E.right.func,E.surjective⟩)

include A in
theorem material_of_shortExact [Balanced (MaterialModuleCat h R)] (hs : S.ShortExact) : IsMaterialExact S := by
  let src : MaterialModuleCat h R := ⟨rightRegular h R,rightRegular_module h A⟩
  refine ⟨linear S.f,linear S.g,((mono_iff_injective A S.f).1 hs.mono_f).inj,((epi_iff_surjective A S.g).1 hs.epi_g).onto,?_⟩
  intro x mx
  constructor
  · intro eq
    obtain ⟨k,⟨lk,ek⟩,_⟩ := rightRegular_hom h A S.X₂.module mx
    let a : src ⟶ S.X₂ := ⟨k,mem_homs.2 lk⟩
    have wa : a ≫ S.g=0 := by
      apply hom_ext
      intro s ms
      have eval : h.value k s=h.bin (S.X₂.fields 3) s x := (rightRegular_hom_value h A lk ms).trans (congrArg (h.bin (S.X₂.fields 3) s) ek)
      exact (h.compose_value lk.func ms).trans ((congrArg (h.value S.g.1) eval).trans (((linear S.g).map_smul _ ms _ mx).trans
        ((congrArg (h.bin (S.X₃.fields 3) s) eq).trans ((S.X₃.module.smul_zero s ms).trans (zero_val (Y:=S.X₃) ms).symm))))
    let f := (hs.fIsKernel).lift (KernelFork.ofι a wa)
    have ex : f ≫ S.f=a := Fork.IsLimit.lift_ι _
    exact ⟨h.value f.1 (R 2),h.value_mem (linear f).func A.one_mem,(h.compose_value (linear f).func A.one_mem).symm.trans ((congrArg (fun u : src ⟶ S.X₂=>h.value u.1 (R 2)) ex).trans ek)⟩
  · rintro ⟨v,mv,ev⟩
    exact (congrArg (h.value S.g.1) ev).symm.trans ((h.compose_value (linear S.f).func mv).symm.trans ((congrArg (fun f : S.X₁ ⟶ S.X₃ => h.value f.1 v) S.zero).trans (zero_val (Y:=S.X₃) mv)))

include A in
theorem shortExact_iff_material [Balanced (MaterialModuleCat h R)] [S.HasHomology] : S.ShortExact ↔ IsMaterialExact S :=
  ⟨material_of_shortExact A S,shortExact_of_material S⟩

end
end Cotorsion.GBC.MaterialModuleCat
