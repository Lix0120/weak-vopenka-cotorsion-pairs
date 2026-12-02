import WvpCpc.GBC.GraphGroupInjections

namespace Cotorsion.GBC.BoundedGraph.GroupRepresentation
open Wilson InternalModule InternalPadic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h} (P : GroupRepresentation N)
noncomputable section

theorem act_integral (a x : A (N:=N)) :
    h.value (P.act a) (integral N x).1=(integral N ((graphAlgebra N).B.op a x)).1 := by
  have e := P.ring.eval_integral a x
  rw [P.product] at e; exact e

theorem eval_unit (a : A (N:=N)) : h.value (P.act a) (integral N (algebraUnit N)).1=(integral N a).1 :=
  (P.act_integral a _).trans (congrArg (fun z=>(integral N z).1) ((graphAlgebra N).mul_one a))

theorem idElement_mem {X : M} (hx : r X (objects h N.set)) : r (integral N (idem hx)).1 (P.space X) :=
  h.mem_image.2 ⟨_,P.D.integral_mem (algebraUnit N),P.eval_unit (idem hx)⟩

theorem eval_idElement {X Y f : M} (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (F : P.Linear (X:=X) (Y:=Y) f) :
    h.value f (integral N (idem hx)).1=(integral N (P.representative hx hy F)).1 := by
  let u := integral N (algebraUnit N)
  have gu : r u.1 P.D.group := P.D.integral_mem _
  have e := (congrArg (h.value · u.1) (P.act_representative hx hy F)).trans (P.extend_value hx f _ gu)
  have eq : h.value (P.endo (identity h X)) u.1=(integral N (idem hx)).1 := P.eval_unit (idem hx)
  rw [eq] at e
  exact e.symm.trans (P.eval_unit _)

theorem liftsAt : P.functor.LiftsAt := by
  intro X hx
  refine ⟨(integral N (idem hx)).1,P.idElement_mem hx,?_⟩
  intro U V k hu hv hk ki f F ex
  obtain ⟨y,ym,eq⟩ := ex
  let a := P.representative hx hv F
  let d := generator (Coefficients.integer N) N.set (tag h U V k) ((tag_mem h).2 ⟨hu,hv,hk⟩)
  have ky : h.value (P.act d) y=(integral N a).1 :=
    (P.mapCode_val ym).symm.trans (eq.trans (P.eval_idElement hx hv F))
  obtain ⟨L,T,ev,back⟩ := P.post_inverse hu hv hk ki
  let b := L a
  have by' : (integral N b).1=y := (congrArg Subtype.val (ev a)).symm.trans (back y ym (integral N a) ky.symm)
  have db : (graphAlgebra N).B.op d b=a := integral_injective N (Subtype.ext ((P.act_integral d b).symm.trans
    ((congrArg (h.value (P.act d)) by').trans ky)))
  let Z := Coefficients.integer N
  let v := Corner.proj Z hx hu b
  let c := Corner.incl Z hx hu v
  let l := P.inducedCode X c
  have lin := P.induced_linear hx hu v
  have map := P.map_linear hu hv hk
  refine ⟨l,lin,h.function_ext (h.compose_function lin.func map.func) F.func (fun x xm => ?_)⟩
  have gm : r x P.D.group := (P.space_closed hx).subset x xm
  have cm : r (h.value l x) (P.space U) := h.value_mem lin.func xm
  have cv : h.value l x=h.value (P.act c) x := h.restrict_value _ xm
  have du : (graphAlgebra N).B.op d (idem hu)=d := by
    simpa only [d,source_tag,if_pos rfl] using Corner.generator_idem Z hu ((tag_mem h).2 ⟨hu,hv,hk⟩)
  have dc : (graphAlgebra N).B.op d c=(graphAlgebra N).B.op a (idem hx) := by
    have ec := Corner.incl_proj Z hx hu b
    change c=_ at ec
    rw [ec,← (graphAlgebra N).assoc,du,← (graphAlgebra N).assoc,db]
  calc
    _ = _ := h.compose_value lin.func xm
    _ = _ := P.mapCode_val cm
    _ = h.value (P.act d) (h.value (P.act c) x) := congrArg (h.value (P.act d)) cv
    _ = h.value (P.act ((graphAlgebra N).B.op d c)) x := (P.act_mul d c x gm).symm
    _ = h.value (P.act ((graphAlgebra N).B.op a (idem hx))) x := congrArg (fun t=>h.value (P.act t) x) dc
    _ = h.value (P.act a) (h.value (P.endo (identity h X)) x) := P.act_mul a _ x gm
    _ = h.value (P.act a) x := congrArg (h.value (P.act a)) (P.fixes hx xm)
    _ = _ := P.representative_value hx hv F x xm

/-- The functor on the graphs on subsets of the internal natural numbers. -/
theorem exists_countable_functor (N : NaturalNumbers h) :
    ∃ B : ModuleFunctor h (InternalInteger.fields N) N.set, B.AlmostFull N ∧ B.PreservesInjections ∧ B.LiftsAt := by
  obtain ⟨P⟩ := exists_representation N
  exact ⟨P.functor,P.almostFull,P.preservesInjections,P.liftsAt⟩

end
end Cotorsion.GBC.BoundedGraph.GroupRepresentation
