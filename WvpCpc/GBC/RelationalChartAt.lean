import WvpCpc.GBC.RelationalPresentation
import WvpCpc.GBC.RelationalExtensions

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section

structure ChartAt (κ : M) where
  D : T.StageCharts κ
  stage : M
  ord : OrdinalIn r stage

variable {T} {κ : M}
def StageCharts.atStage (D : T.StageCharts κ) {b : M} (ob : OrdinalIn r b) : T.ChartAt κ := ⟨D,b,ob⟩

namespace ChartAt
variable (P : T.ChartAt κ)
abbrev H := T.obj P.stage
abbrev C (_P : T.ChartAt κ) := T.category L κ
abbrev stages := smallSubsets h P.H κ
abbrev rep := P.D.rep P.stage
abbrev inc := P.D.inc P.stage
abbrev back := P.D.back P.stage
abbrev res := P.D.res P.stage
abbrev inclusionKey := P.D.inclusionKey P.stage
abbrev identityArrow := P.D.identityArrow P.stage
abbrev restrictionArrow := P.D.restrictionArrow P.stage
abbrev presentation := P.D.presentation P.ord

theorem spec {U : M} (hu : r U P.stages) : InducedChart L P.C.objects P.H U (P.rep U) (P.inc U) (P.back U) := P.D.spec P.ord hu
theorem inc_hom {U : M} (hu : r U P.stages) : L.InjHom (P.rep U) P.H (P.inc U) := P.D.inc_hom P.ord hu
theorem res_hom {U V : M} (hu : r U P.stages) (hv : r V P.stages) (uv : SubsetOf r U V) :
    L.InjHom (P.rep U) (P.rep V) (P.res U V) := P.D.res_hom P.ord hu hv uv
theorem res_inc {U V : M} (hu : r U P.stages) (hv : r V P.stages) (uv : SubsetOf r U V) :
    h.compose (P.res U V) (P.inc V)=P.inc U := P.D.res_inc P.ord hu hv uv
theorem res_comp {U V W : M} (hu : r U P.stages) (hv : r V P.stages) (hw : r W P.stages)
    (uv : SubsetOf r U V) (vw : SubsetOf r V W) : h.compose (P.res U V) (P.res V W)=P.res U W := P.D.res_comp P.ord hu hv hw uv vw
theorem rep_class : h.ClassMap P.rep := P.D.rep_class (h.classMap_const _) h.classMap_id
theorem inc_class : h.ClassMap P.inc := P.D.inc_class (h.classMap_const _) h.classMap_id
theorem back_class : h.ClassMap P.back := P.D.back_class (h.classMap_const _) h.classMap_id
theorem res_class {U V : M → M} (cu : h.ClassMap U) (cv : h.ClassMap V) : h.ClassMap (fun p=>P.res (U p) (V p)) :=
  P.D.factor_class (h.classMap_const _) cv (cu.comp h P.inc_class)

def restrictVector {X : Fields M} (a x : M) := h.bin (X 3) (ContractedMonoidRing.elem (TwoElementRing.coefficients N) P.C.monoid a) x

variable (F : L.Presheaf)
def baseValue (z U : M) := F.pull (P.inc U) z
def point (U V x : M) := F.pull (P.res U V) x

private theorem pull_class {a x : M → M} (ca : h.ClassMap a) (cx : h.ClassMap x) : h.ClassMap (fun p => F.pull (a p) (x p)) := by
  simpa only [Function.comp_def,h.first_pair,h.second_pair] using (ca.pair h cx).comp h F.pull_class

theorem baseValue_class (z : M) : h.ClassMap (P.baseValue F z) := pull_class F P.inc_class (h.classMap_const _)
theorem point_class {U V x : M → M} (cu : h.ClassMap U) (cv : h.ClassMap V) (cx : h.ClassMap x) :
    h.ClassMap (fun p => P.point F (U p) (V p) (x p)) := pull_class F (P.res_class cu cv) cx
private theorem notBase_class (z : M) : {t | h.second t≠P.baseValue F z (h.first t)} ∈ classes :=
  h.class_neg (h.classMap_second.equalizer h (h.classMap_first.comp h (P.baseValue_class F z)))
def reducedBasis (z U : M) := h.classSection (P.notBase_class F z) U (F.obj (P.rep U))
theorem reducedBasis_class (z : M) : h.ClassMap (P.reducedBasis F z) :=
  h.classMap_classSection _ h.classMap_id (P.rep_class.comp h F.obj_class)
theorem mem_reducedBasis {z U x : M} : r x (P.reducedBasis F z U) ↔ r x (F.obj (P.rep U)) ∧ x≠P.baseValue F z U := by simp [reducedBasis,h.mem_classSection]
theorem baseValue_mem {z U : M} (mz : r z (F.obj P.H)) (hu : r U P.stages) : r (P.baseValue F z U) (F.obj (P.rep U)) :=
  F.mem (P.C.valid _ (P.spec hu).member) (P.inc_hom hu) mz
theorem point_mem {U V x : M} (hu : r U P.stages) (hv : r V P.stages) (uv : SubsetOf r U V) (mx : r x (F.obj (P.rep V))) :
    r (P.point F U V x) (F.obj (P.rep U)) := F.mem (P.C.valid _ (P.spec hu).member) (P.res_hom hu hv uv) mx
theorem point_reduced {z U V x : M} (hu : r U P.stages) (hv : r V P.stages) (uv : SubsetOf r U V) (mx : r x (P.reducedBasis F z V)) :
    P.point F U V x=P.baseValue F z U ∨ r (P.point F U V x) (P.reducedBasis F z U) := by
  by_cases e : P.point F U V x=P.baseValue F z U
  · exact Or.inl e
  · exact Or.inr ((P.mem_reducedBasis F).2 ⟨P.point_mem F hu hv uv ((P.mem_reducedBasis F).1 mx).1,e⟩)
theorem point_base {z U V : M} (mz : r z (F.obj P.H)) (hu : r U P.stages) (hv : r V P.stages) (uv : SubsetOf r U V) :
    P.point F U V (P.baseValue F z V)=P.baseValue F z U :=
  (F.comp (P.res_hom hu hv uv) (P.inc_hom hv) mz).trans (congrArg (fun a => F.pull a z) (P.res_inc hu hv uv))
theorem point_comp {U V W x : M} (hu : r U P.stages) (hv : r V P.stages) (hw : r W P.stages) (uv : SubsetOf r U V) (vw : SubsetOf r V W)
    (mx : r x (F.obj (P.rep W))) : P.point F U V (P.point F V W x)=P.point F U W x :=
  (F.comp (P.res_hom hu hv uv) (P.res_hom hv hw vw) mx).trans (congrArg (fun a => F.pull a x) (P.res_comp hu hv hw uv vw))
theorem point_self {U x : M} (hu : r U P.stages) (mx : r x (F.obj (P.rep U))) : P.point F U U x=x := by
  change F.pull (h.compose (P.inc U) (P.back U)) x=x
  rw [(P.spec hu).left,F.id (P.C.valid _ (P.spec hu).member) mx]
end ChartAt
end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
