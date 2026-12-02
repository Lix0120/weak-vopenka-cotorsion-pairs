import WvpCpc.GBC.AffineGame
import WvpCpc.GBC.FiberTranslationSections

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} (D : Charts (h:=h) H I S) (F : Presheaf h) (N : NaturalNumbers h) (z : M)
noncomputable section

/-- A compatible family of nonbase elements on the finite collapse conditions. -/
structure CollapseThread where
  stage : M → M
  label : M → M
  stage_class : h.ClassMap stage
  label_class : h.ClassMap label
  stage_mem : ∀ p, r p (N.words (h.first H)) → r (stage p) (smallSubsets h H I)
  label_mem : ∀ p, r p (N.words (h.first H)) → r (label p) (D.reducedBasis F z (stage p))
  cover : ∀ p, r p (N.words (h.first H)) → SubsetOf r (h.range p) (stage p)
  extend : ∀ p, r p (N.words (h.first H)) → ∀ q, r q (N.words (h.first H)) → SubsetOf r p q →
    SubsetOf r (stage p) (stage q) ∧ D.point F (stage p) (stage q) (label q)=label p

variable {z} (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
variable {E : Fields M} {j q : M}
private abbrev L := Presheaf.linearization N (Presheaf.injections (h:=h) H gH) I S

include sub in
/-- The extension in §3 splits if the only presheaf thread in the collapse
is the restriction of z. -/
theorem section_of_no_collapse_thread (bound : I=N.omegaOne) (mz : r z (F.obj H))
    (unique : IsEmpty (D.CollapseThread F N z)) (mE : RightModule h (twoElementAlgebra N I S).fields E)
    (seq : ExactSequence h ((twoElementAlgebra N I S).fields 0) (Presheaf.augmentationKernel N I S F) E (L (I:=I) (S:=S) N gH).fields j q) :
    ∃ f, Linear h ((twoElementAlgebra N I S).fields 0) (L (I:=I) (S:=S) N gH).fields E f ∧
      ∀ x, r x ((L (I:=I) (S:=S) N gH).fields 0) → h.value q (h.value f x)=x := by
  obtain ⟨o,co,mo⟩ := D.exists_origins F N sub gH mE seq
  let tr := D.fiberTranslations F N sub gH mE seq co mo mz
  have count : CardLE h (TwoElementRing.coefficients N).carrier N.set := by
    apply CardLE.of_subset
    intro x mx
    obtain ⟨a,rfl⟩ := (TwoElementRing.mem_carrier h).1 mx
    cases a
    · exact N.zero
    · exact N.succ N.zero
  rcases tr.affine_section_or_collapse sub gH mz bound count with sec | thread
  · obtain ⟨f,sec⟩ := sec
    obtain ⟨w,mw,_⟩ := D.fiberFamily_of_coordinates F N sub gH mE seq co mo mz sec.mem sec.restrict
    exact (D.section_iff_fiberFamily sub gH N mE seq).2 ⟨w,mw⟩
  · let t := Classical.choice thread
    exact (unique.false ⟨t.stage,t.label,t.stage_class,t.label_class,t.stage_mem,t.label_mem,t.cover,t.extend⟩).elim

end
end Cotorsion.GBC.BoundedGraph.Charts
