import WvpCpc.GBC.RelationalFunctors
import WvpCpc.GBC.GlobalSubgraphCharts

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InverseSystem.Material BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {L : RelationalLanguage N}
noncomputable section

theorem induced_class (L : RelationalLanguage N) {X U : M → M} (cx : h.ClassMap X) (cu : h.ClassMap U) :
    h.ClassMap (fun p => L.induced (X p) (U p)) := by
  let e (p : M) := h.interSet (relation (h:=h) (h.first (h.first p)) (h.second p))
    (h.functions (h.value L.arity (h.second p)) (h.second (h.first p)))
  have ce : h.ClassMap e := h.classMap_interSet (relation_class (h.classMap_first.comp h h.classMap_first) h.classMap_second)
    (ModelOps.classMap_functions h ((h.classMap_const L.arity).apply h h.classMap_second) (h.classMap_first.comp h h.classMap_second))
  have c := cu.pair h (ce.table_params h (cx.pair h cu) (h.classMap_const L.symbols))
  convert c using 1
  funext p
  apply congrArg (h.opair (U p))
  apply h.extensional
  intro t
  simp [induced,h.mem_table,e]

theorem InjHom.into_induced {X Y U f : M} (sX : L.Structure X) (F : L.InjHom X Y f) (inside : SubsetOf r (h.range f) U) :
    L.InjHom X (L.induced Y U) f := by
  have m {x : M} (mx : r x (h.first X)) := inside _ (h.mem_range.2 ⟨x,h.entry_value F.func mx⟩)
  have ff : IsFunction r (h.first X) U f := h.IsFunction_of_values F.func (fun _ mx => m mx)
  have fi : IsFunction r (h.first X) (h.first (L.induced Y U)) f := (L.induced_carrier _ _).symm ▸ ff
  exact ⟨⟨fi,fun s ms t mt => (L.mem_induced ms).2 ⟨F.preserve s ms t mt,h.compose_function (sX.tuples _ ms _ mt) ff⟩⟩,fi,F.inj.inj⟩

structure InducedChart (L : RelationalLanguage N) (S H U K f g : M) : Prop where
  member : r K S
  forward : L.Hom K (L.induced H U) f
  back : L.Hom (L.induced H U) K g
  left : h.compose f g=h.identity (h.first K)
  right : h.compose g f=h.identity U

namespace InducedChart
variable {S H U K f g : M} (C : InducedChart L S H U K f g)
include C
theorem forward_func : IsFunction r (h.first K) U f := by simpa only [induced_carrier] using C.forward.func
theorem back_func : IsFunction r U (h.first K) g := by simpa only [induced_carrier] using C.back.func
theorem right_value {x : M} (mx : r x U) : h.value f (h.value g x)=x :=
  (h.compose_value C.back_func mx).symm.trans ((congrArg (fun t => h.value t x) C.right).trans (h.identity_value mx))
theorem left_value {x : M} (mx : r x (h.first K)) : h.value g (h.value f x)=x :=
  (h.compose_value C.forward_func mx).symm.trans ((congrArg (fun t => h.value t x) C.left).trans (h.identity_value mx))
theorem inc_hom (sub : SubsetOf r U (h.first H)) : L.InjHom K H f := by
  have ff := Model.IsFunction_mono C.forward_func sub
  exact ⟨⟨ff,fun s ms t mt => ((L.mem_induced ms).1 (C.forward.preserve s ms t mt)).1⟩,ff,
    fun _ mx _ my e => (C.left_value mx).symm.trans ((congrArg (h.value g) e).trans (C.left_value my))⟩
theorem back_hom : L.InjHom (L.induced H U) K g := by
  refine ⟨C.back,C.back.func,fun x mx y my e => ?_⟩
  simp only [induced_carrier] at mx my
  exact (C.right_value mx).symm.trans ((congrArg (h.value f) e).trans (C.right_value my))
theorem range_eq : h.range f=U := by
  apply h.extensional
  intro y
  rw [InternalModule.FreeModule.word_range C.forward_func]
  exact ⟨fun ⟨_,mx,e⟩ => e ▸ h.value_mem C.forward_func mx,fun my => ⟨_,h.value_mem C.back_func my,C.right_value my⟩⟩
end InducedChart

theorem inducedChart_class {S H U K f g : M → M} (cS : h.ClassMap S) (cH : h.ClassMap H) (cU : h.ClassMap U)
    (cK : h.ClassMap K) (cf : h.ClassMap f) (cg : h.ClassMap g) :
    {p | InducedChart L (S p) (H p) (U p) (K p) (f p) (g p)} ∈ classes := by
  have ci := L.induced_class cH cU
  have c := h.class_conj (cK.membership h cS) (h.class_conj (L.hom_class cK ci cf) (h.class_conj (L.hom_class ci cK cg)
    (h.class_conj ((h.classMap_compose cf cg).equalizer h ((cK.comp h h.classMap_first).comp h h.classMap_identity))
      ((h.classMap_compose cg cf).equalizer h (cU.comp h h.classMap_identity)))))
  convert c using 1
  ext p
  exact ⟨fun q => ⟨q.member,q.forward,q.back,q.left,q.right⟩,fun ⟨m,i,b,l,rr⟩ => ⟨m,i,b,l,rr⟩⟩

namespace GenericReverseSystem
variable (T : L.GenericReverseSystem) (κ : M)

structure StageCharts where
  data : M → M
  internal : h.ClassMap data
  chart : ∀ b, OrdinalIn r b → ∀ U, r U (smallSubsets h (T.obj b) κ) →
    let v := data (h.opair b U)
    InducedChart L (T.objects κ) (T.obj b) U (h.first v) (h.first (h.second v)) (h.second (h.second v))

theorem stageCharts : Nonempty (T.StageCharts κ) := by
  let cB := h.classMap_first.comp h h.classMap_first
  let cU := h.classMap_first.comp h h.classMap_second
  let cK := h.classMap_second.comp h h.classMap_first
  let cp := h.classMap_second.comp h h.classMap_second
  let C := {p | InducedChart L (T.objects κ) (T.obj (h.first (h.first p))) (h.second (h.first p))
    (h.first (h.second p)) (h.first (h.second (h.second p))) (h.second (h.second (h.second p)))}
  have cc : C ∈ classes := inducedChart_class (h.classMap_const _) (cB.comp h T.obj_class) cU cK
    (cp.comp h h.classMap_first) (cp.comp h h.classMap_second)
  obtain ⟨choose,cchoose,pick⟩ := h.choiceMap cc
  have rel (b U v : M) : Rel r C (h.opair b U) v ↔
      InducedChart L (T.objects κ) (T.obj b) U (h.first v) (h.first (h.second v)) (h.second (h.second v)) := by simp [C,h.rel_iff]
  refine ⟨⟨choose,cchoose,fun b ob U mu => (rel b U _).1 (pick _ ?_)⟩⟩
  obtain ⟨K,mK,g,f,bk,fw,left,right⟩ := T.exists_chart ob ((mem_smallSubsets h).1 mu).1 ((mem_smallSubsets h).1 mu).2
  refine ⟨h.opair K (h.opair f g),(rel b U _).2 ?_⟩
  simp only [h.first_pair,h.second_pair]
  have ff : IsFunction r (h.first K) U f := by simpa only [induced_carrier] using fw.func
  have gf : IsFunction r U (h.first K) g := by simpa only [induced_carrier] using bk.func
  exact ⟨mK,fw,bk,h.function_ext (h.compose_function ff gf) (h.identity_function _) (fun x mx => (h.compose_value ff mx).trans ((right _ mx).trans (h.identity_value mx).symm)),
    h.function_ext (h.compose_function gf ff) (h.identity_function _) (fun x mx => (h.compose_value gf mx).trans ((left _ mx).trans (h.identity_value mx).symm))⟩
end GenericReverseSystem
end
end Cotorsion.GBC.RelationalLanguage
