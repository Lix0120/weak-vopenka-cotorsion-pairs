import WvpCpc.GBC.RelationalFiberTranslations
import WvpCpc.GBC.RelationalAffineGame
import WvpCpc.GBC.Precover

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M}
variable (D : T.ChartAt κ) (F : L.Presheaf) {z : M}
noncomputable section
local notation "k" => TwoElementRing.coefficients N
local notation "K" => F.augmentationKernel D.C
local notation "J" => D.stages

/-- Vanishing of compatible reduced coordinates gives Hom(Mβ,Kα) = 0. -/
theorem hom_zero_of_coordinates (mz : r z (F.obj D.H))
    (van : ∀ v : M → M, h.ClassMap v →
      (∀ i, r i J → r (v i) (coefficients k (D.reducedBasis F z i))) →
      (∀ i, r i J → ∀ j, r j J → SubsetOf r i j → h.value (D.push F k z i j) (v j)=v i) →
      ∀ i, r i J → v i=FreeModule.zero k (D.reducedBasis F z i))
    {f : M} (lin : Linear h (D.C.algebra.fields 0) D.sourceModule.fields K f) :
    ∀ x, r x (D.sourceModule.fields 0) → h.value f x=K 1 := by
  let A := D.presentation
  let g := A.evalHom k f
  have src := D.sourceModule.module D.C.algebra
  have tgt := kernel_module h D.C.algebra_ring (F.rightModule D.C) ((Presheaf.terminal L).rightModule D.C) ((Presheaf.augmentation F).moduleMap_linear D.C)
  have sec := A.section_of_hom k D.sourceModule D.C.algebra tgt lin
  have m (i : M) (mi : r i J) : r (h.value g i) (D.kernelCorner F i) := (D.mem_kernelCorner F).2 ⟨h.value_mem sec.func mi,sec.fixed i mi⟩
  let v (i : M) := h.value (D.toCoordinates F k z i) (h.value g i)
  have cv : h.ClassMap v := (D.toCoordinates_class F k z).apply h ((h.classMap_const g).apply h h.classMap_id)
  have mv (i : M) (mi : r i J) : r (v i) (coefficients k (D.reducedBasis F z i)) :=
    h.value_mem (D.toCoordinates_spec F k z i).1.func ((mem_kernelCarrier h).1 ((D.mem_kernelCorner F).1 (m _ mi)).1).1
  have encode (i : M) (mi : r i J) : h.value (D.fromCoordinates F k z i) (v i)=h.value g i :=
    D.encode_decode_corner F mz mi (m i mi)
  have zero := van v cv mv (fun i mi j mj ij => by
    obtain ⟨inj,_,_⟩ := D.kernelCoordinates F mz mi
    apply inj.inj _ (h.value_mem (D.push_spec F k z mi mj ij).1.func (mv j mj)) _ (mv i mi)
    exact (D.restrict_encode_corner F mz mi mj ij ⟨_,mv j mj⟩).symm.trans
      ((congrArg (D.restrictVector (X:=K) (D.restrictionArrow i j)) (encode j mj)).trans ((sec.restrict i mi j mj ij).trans (encode i mi).symm)))
  let f₀ := constantMap h (D.sourceModule.fields 0) (K 1)
  have l₀ : Linear h (D.C.algebra.fields 0) D.sourceModule.fields K f₀ := zero_linear h src tgt
  have eq := A.eq_of_evaluation N D.sourceModule D.C.algebra tgt lin l₀ (by
    apply h.function_ext sec.func (A.section_of_hom k D.sourceModule D.C.algebra tgt l₀).func
    intro i mi
    change h.value g i=h.value (A.evalHom k f₀) i
    apply Eq.trans _ ((A.evalHom_value k mi).trans
      (constantMap_value h (K 1) (show r (A.delta k i) (D.sourceModule.fields 0) from A.delta_mem k mi))).symm
    exact (encode i mi).symm.trans ((congrArg (h.value (D.fromCoordinates F k z i)) (zero i mi)).trans
      (congrArg Subtype.val (map_zero (D.encode F k mz mi)))))
  exact fun x mx => (congrArg (fun t => h.value t x) eq).trans (constantMap_value h _ mx)

/-- The affine game gives Ext¹(Mβ,Kα) = 0 once every system of translations has a section. -/
theorem orthogonal_of_affine_sections (mz : r z (F.obj D.H))
    (sections : ∀ tr : D.Translations F k z, ∃ f, (tr.affineSystem mz).Section h.emptySet f) :
    Orthogonal h (fun _ => ∅) D.C.algebra.fields D.sourceModule.fields K := by
  intro E m j q s
  have mE := (isModule_iff_rightModule h _ _ E).1 m
  have seq := (shortExact_iff h _).1 s
  obtain ⟨o,co,mo⟩ := D.exists_origins mE seq
  let tr := D.fiberTranslations F mE seq co mo mz
  obtain ⟨f,sec⟩ := sections tr
  exact (hasSection_iff h _).2 (D.section_of_coordinates F mE seq co mo mz sec.mem sec.restrict)

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
