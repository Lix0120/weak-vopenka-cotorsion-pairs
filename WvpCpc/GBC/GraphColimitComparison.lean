import WvpCpc.GBC.GraphCountableFactor

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

theorem inducedGraph_all {X : M} (gx : IsGraph r X) : inducedGraph h X (h.first X)=X := by
  obtain ⟨V,E,p,edge⟩ := gx
  obtain rfl := h.ordered_iff.1 p
  simp only [inducedGraph,h.first_pair,h.second_pair]
  apply congrArg (h.opair V) (show h.interSet E (h.product V V)=E from ?_)
  apply h.extensional
  intro t
  rw [h.mem_interSet]
  refine ⟨And.left,fun m => ⟨m,?_⟩⟩
  obtain ⟨a,b,ha,hb,eq⟩ := edge _ m
  exact (h.ordered_iff.1 eq) ▸ h.pair_mem_product.2 ⟨ha,hb⟩

namespace ModuleFunctor
variable {R : RingFields M} {I S : M} (B : ModuleFunctor h R I) (C : GlobalCharts (h:=h) I S)
variable (sub : SubsetOf r S (objects h I)) (N : NaturalNumbers h) {p : M} (ip : Injection h (h.product N.set I) I p)
noncomputable section

private def cmpValue (t : M) :=
  let X := h.first t
  let w := h.second t
  h.value (B.map ((C.chart X).rep (repIndex h w)) X ((C.chart X).inc (repIndex h w))) (repValue h w)

private theorem cmpValue_class : h.ClassMap (B.cmpValue C) := by
  have cp := h.classMap_second.comp h (chosenMember_class (h:=h))
  have ci := cp.comp h h.classMap_first
  exact (B.map_class (C.rep_class h.classMap_first ci) h.classMap_first (C.inc_class h.classMap_first ci)).apply h (cp.comp h h.classMap_second)

def comparison (X : M) := h.table _ (B.cmpValue_class C) X ((B.stages C).colimit X)

theorem comparison_class : h.ClassMap (B.comparison C) := (B.cmpValue_class C).table h (B.stages C).colimit_class

include sub ip in
theorem comparison_spec {X : M} (mX : r X (objects h I)) :
    Linear h (R 0) ((B.stages C).fields R X) (B.obj X) (B.comparison C X) ∧
      ∀ i, r i (smallSubsets h X I) → ∀ x, r x ((B.stages C).obj X i 0) →
        h.value (B.comparison C X) ((B.stages C).ι X i x)=h.value (B.map ((C.chart X).rep i) X ((C.chart X).inc i)) x := by
  let D := B.stages C
  have gx := ((mem_objects h).1 mX).2
  let G := B.stageDiagram C sub gx N ip
  let f := h.identity (h.first X)
  obtain ⟨a,⟨lin,ev⟩,_⟩ := B.to_bounded C sub N ip gx mX (IsGraphHom.id (h:=h) X gx)
  have e {i : M} (hi : r i (D.index X)) : onChart C X f i=(C.chart X).inc i := by
    have inc := ((mem_graphInjections h).1 ((C.chart X).inc_inj sub gx hi)).2.func
    exact h.function_ext (h.compose_function inc (h.identity_function _)) inc (fun x mx => (h.compose_value inc mx).trans (h.identity_value (h.value_mem inc mx)))
  have eval (i : M) (hi : r i (D.index X)) (x : M) (mx : r x (D.obj X i 0)) :
      h.value a (D.ι X i x)=h.value (B.map ((C.chart X).rep i) X ((C.chart X).inc i)) x := by
    have q := ev i hi x mx
    rwa [e hi] at q
  obtain ⟨_,ff,_⟩ := h.table_function (B.cmpValue_class C) X (D.colimit X)
  have spec (w : M) (mw : r w (D.colimit X)) : h.value (B.comparison C X) w=h.value a w := by
    obtain ⟨hi,mx,q⟩ := representation G mw
    have ev' := (eval _ hi _ mx).symm.trans (congrArg (h.value a) q.symm)
    rw [comparison,h.table_val _ _ _ _ mw]
    apply Eq.trans _ ev'
    exact congrArg₂ (fun T u => h.value (B.map ((C.chart T).rep (repIndex h u)) T ((C.chart T).inc (repIndex h u))) (repValue h u)) (h.first_pair X w) (h.second_pair X w)
  have eq : B.comparison C X=a := h.function_ext (h.IsFunction_of_values ff (fun w mw => (spec w mw).symm ▸ h.value_mem lin.func mw)) lin.func spec
  exact eq.symm ▸ ⟨lin,eval⟩

theorem top_stage {X : M} (mX : r X (objects h I)) : r (h.first X) (smallSubsets h X I) := by
  have sub := vertices h mX
  have fi := h.identity_function (h.first X)
  exact (mem_smallSubsets h).2 ⟨fun _ m => m,h.identity _,h.IsFunction_of_values fi (fun x mx => (h.identity_value mx).symm ▸ sub x mx),
    fun x mx y my e => (h.identity_value mx).symm.trans (e.trans (h.identity_value my))⟩

include sub ip in
theorem comparison_bijection {X : M} (mX : r X (objects h I)) :
    Injection h ((B.stages C).colimit X) (B.obj X 0) (B.comparison C X) ∧ Surjection h ((B.stages C).colimit X) (B.obj X 0) (B.comparison C X) := by
  let D := B.stages C
  let W := h.first X
  have gx := ((mem_objects h).1 mX).2
  let A := C.chart X
  let G := B.stageDiagram C sub gx N ip
  have hw := top_stage mX
  have K := A.chart W hw
  have mk := sub _ K.member
  have a := ((mem_graphInjections h).1 (A.inc_inj sub gx hw)).1
  have b : IsGraphHom r X (A.rep W) (A.back W) := by
    have b := K.back
    change IsGraphHom r (inducedGraph h X (h.first X)) (A.rep W) (A.back W) at b
    rwa [inducedGraph_all gx] at b
  obtain ⟨lin,ev⟩ := B.comparison_spec C sub N ip mX
  have inv1 := (B.comp _ _ _ _ _ mk mX mk a b).trans ((congrArg (B.map (A.rep W) (A.rep W)) K.left).trans (B.identity _ mk))
  have inv2 := (B.comp _ _ _ _ _ mX mk mX b a).trans ((congrArg (B.map X X) K.right).trans (B.identity _ mX))
  have fw := B.linear _ _ _ mk mX a
  have bw := B.linear _ _ _ mX mk b
  have inject (x : M) (mx : r x (D.obj X W 0)) (y : M) (my : r y (D.obj X W 0)) (e : h.value (B.map (A.rep W) X (A.inc W)) x = h.value (B.map (A.rep W) X (A.inc W)) y) : x=y := by
    have undo (q : M) (mq : r q (D.obj X W 0)) : h.value (B.map X (A.rep W) (A.back W)) (h.value (B.map (A.rep W) X (A.inc W)) q)=q :=
      (h.compose_value fw.func mq).symm.trans ((congrArg (fun s => h.value s q) inv1).trans (h.identity_value mq))
    exact (undo x mx).symm.trans ((congrArg (h.value (B.map X (A.rep W) (A.back W))) e).trans (undo y my))
  have rep (w : M) (mw : r w (D.colimit X)) : ∃ x, r x (D.obj X W 0) ∧ w=D.ι X W x := by
    obtain ⟨i,hi,x,mx,rfl⟩ := D.mem_colimit.1 mw
    have iw := ((mem_smallSubsets h).1 hi).1
    exact ⟨_,h.value_mem (G.linear _ hi _ hw iw).func mx,(ι_map G hi hw iw mx).symm⟩
  refine ⟨⟨lin.func,?_⟩,⟨lin.func,?_⟩⟩
  · intro u mu v mv e
    obtain ⟨x,mx,rfl⟩ := rep u mu
    obtain ⟨y,my,rfl⟩ := rep v mv
    rw [ev W hw x mx,ev W hw y my] at e
    exact congrArg (D.ι X W) (inject x mx y my e)
  · intro x mx
    have mb := h.value_mem bw.func mx
    exact ⟨_,D.ι_mem hw mb,(ev W hw _ mb).trans ((h.compose_value bw.func mx).symm.trans ((congrArg (fun s => h.value s x) inv2).trans (h.identity_value mx)))⟩

end
end ModuleFunctor
end Cotorsion.GBC.BoundedGraph
