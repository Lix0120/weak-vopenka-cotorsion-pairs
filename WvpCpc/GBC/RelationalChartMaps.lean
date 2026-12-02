import WvpCpc.GBC.RelationalStageCharts

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson InverseSystem.Material InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M}
noncomputable section

theorem object_vertices {C : M} (mC : r C (T.objects κ)) : SubsetOf r (h.first C) κ := by
  obtain ⟨A,ma,t,_,rfl⟩ := h.mem_product.1 (T.mem_objects.1 mC).1
  simpa only [h.first_pair] using (h.mem_powerSet _ _).1 ma

theorem hom_range_small {C H f : M} (mC : r C (T.objects κ)) (F : L.Hom C H f) :
    r (h.range f) (smallSubsets h H κ) := by
  have c := (h.classMap_const f).apply h h.classMap_id
  have e : h.range f=h.classImage c (h.first C) := h.extensional _ _ (fun i => (FreeModule.word_range F.func).trans (h.mem_classImage c _ _).symm)
  refine (mem_smallSubsets h).2 ⟨?_,e.symm ▸ (CardLE.image_le c).trans (CardLE.of_subset (object_vertices mC))⟩
  intro i mi
  obtain ⟨x,mx,rfl⟩ := (FreeModule.word_range F.func).1 mi
  exact h.value_mem F.func mx

namespace StageCharts
variable (D : T.StageCharts κ)
def rep (b U : M) := h.first (D.data (h.opair b U))
def inc (b U : M) := h.first (h.second (D.data (h.opair b U)))
def back (b U : M) := h.second (h.second (D.data (h.opair b U)))

theorem rep_class {b U : M → M} (cb : h.ClassMap b) (cu : h.ClassMap U) : h.ClassMap (fun x => D.rep (b x) (U x)) :=
  ((cb.pair h cu).comp h D.internal).comp h h.classMap_first
theorem inc_class {b U : M → M} (cb : h.ClassMap b) (cu : h.ClassMap U) : h.ClassMap (fun x => D.inc (b x) (U x)) :=
  (((cb.pair h cu).comp h D.internal).comp h h.classMap_second).comp h h.classMap_first
theorem back_class {b U : M → M} (cb : h.ClassMap b) (cu : h.ClassMap U) : h.ClassMap (fun x => D.back (b x) (U x)) :=
  (((cb.pair h cu).comp h D.internal).comp h h.classMap_second).comp h h.classMap_second

theorem spec {b U : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ)) :
    InducedChart L (T.objects κ) (T.obj b) U (D.rep b U) (D.inc b U) (D.back b U) := D.chart b ob U mu

theorem inc_hom {b U : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ)) :
    L.InjHom (D.rep b U) (T.obj b) (D.inc b U) := (D.spec ob mu).inc_hom ((mem_smallSubsets h).1 mu).1

def factor (b U f : M) := h.compose f (D.back b U)
def res (b U V : M) := D.factor b V (D.inc b U)

theorem factor_class {b U f : M → M} (cb : h.ClassMap b) (cu : h.ClassMap U) (cf : h.ClassMap f) :
    h.ClassMap (fun x => D.factor (b x) (U x) (f x)) := h.classMap_compose cf (D.back_class cb cu)

theorem factor_hom {b U C f : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ)) (sC : L.Structure C)
    (F : L.InjHom C (T.obj b) f) (inside : SubsetOf r (h.range f) U) : L.InjHom C (D.rep b U) (D.factor b U f) :=
  (F.into_induced sC inside).comp sC (D.spec ob mu).back_hom

theorem factor_expand {b U C f : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ)) (F : L.InjHom C (T.obj b) f)
    (inside : SubsetOf r (h.range f) U) : h.compose (D.factor b U f) (D.inc b U)=f := by
  have ff := h.IsFunction_of_values F.func (fun x mx => inside _ (h.mem_range.2 ⟨x,h.entry_value F.func mx⟩))
  have chart := D.spec ob mu
  exact (Model.compose_assoc_values ff chart.back_func chart.forward_func).trans
    ((congrArg (h.compose f) chart.right).trans (Model.compose_identity_values ff))

theorem res_hom {b U V : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ)) (mv : r V (smallSubsets h (T.obj b) κ))
    (uv : SubsetOf r U V) : L.InjHom (D.rep b U) (D.rep b V) (D.res b U V) :=
  D.factor_hom ob mv (T.mem_objects.1 (D.spec ob mu).member).2.1 (D.inc_hom ob mu) ((D.spec ob mu).range_eq.symm ▸ uv)

theorem res_inc {b U V : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ)) (mv : r V (smallSubsets h (T.obj b) κ))
    (uv : SubsetOf r U V) : h.compose (D.res b U V) (D.inc b V)=D.inc b U :=
  D.factor_expand ob mv (D.inc_hom ob mu) ((D.spec ob mu).range_eq.symm ▸ uv)

private theorem cancel_inc {b U X f g : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ))
    (F : IsFunction r X (h.first (D.rep b U)) f) (G : IsFunction r X (h.first (D.rep b U)) g)
    (eq : h.compose f (D.inc b U)=h.compose g (D.inc b U)) : f=g := by
  apply h.function_ext F G
  intro x mx
  apply (D.inc_hom ob mu).inj.inj _ (h.value_mem F mx) _ (h.value_mem G mx)
  exact (h.compose_value F mx).symm.trans ((congrArg (fun t => h.value t x) eq).trans (h.compose_value G mx))

theorem res_comp {b U V W : M} (ob : OrdinalIn r b) (mu : r U (smallSubsets h (T.obj b) κ))
    (mv : r V (smallSubsets h (T.obj b) κ)) (mw : r W (smallSubsets h (T.obj b) κ)) (uv : SubsetOf r U V) (vw : SubsetOf r V W) :
    h.compose (D.res b U V) (D.res b V W)=D.res b U W := by
  have uw : SubsetOf r U W := fun x m => vw _ (uv x m)
  have a := (D.res_hom ob mu mv uv).func
  have b' := (D.res_hom ob mv mw vw).func
  apply D.cancel_inc ob mw (h.compose_function a b') (D.res_hom ob mu mw uw).func
  rw [Model.compose_assoc_values a b' (D.inc_hom ob mw).func,D.res_inc ob mv mw vw,D.res_inc ob mu mv uv,D.res_inc ob mu mw uw]

theorem factor_comp {b X Y a f : M} (ob : OrdinalIn r b) (mx : r X (T.objects κ)) (my : r Y (T.objects κ))
    (A : L.InjHom X Y a) (F : L.InjHom Y (T.obj b) f) :
    h.compose a (D.factor b (h.range f) f)=
      h.compose (D.factor b (h.range (h.compose a f)) (h.compose a f)) (D.res b (h.range (h.compose a f)) (h.range f)) := by
  have sx := (T.mem_objects.1 mx).2.1
  have sy := (T.mem_objects.1 my).2.1
  have af := A.comp sx F
  have mf := hom_range_small my F.toHom
  have mc := hom_range_small mx af.toHom
  have vu := BoundedGraph.Charts.range_comp_subset (h:=h) A.func F.func
  have u := (D.factor_hom ob mf sy F (fun _ m => m)).func
  have v := (D.factor_hom ob mc sx af (fun _ m => m)).func
  have w := (D.res_hom ob mc mf vu).func
  apply D.cancel_inc ob mf (h.compose_function A.func u) (h.compose_function v w)
  rw [Model.compose_assoc_values A.func u (D.inc_hom ob mf).func,D.factor_expand ob mf F (fun _ m => m),
    Model.compose_assoc_values v w (D.inc_hom ob mf).func,D.res_inc ob mc mf vu,D.factor_expand ob mc af (fun _ m => m)]

end StageCharts
end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
