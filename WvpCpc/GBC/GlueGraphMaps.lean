import WvpCpc.GBC.SubgraphTails

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S A Y : M} (D : Charts (h:=h) H I S) (Q : TailCover (h:=h) H I A)
noncomputable section

theorem eval_agree {y : M → M} {U V : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I))
    (uv : SubsetOf r U V) (eq : h.compose (D.factor V (D.inc U)) (y V)=y U) {x : M} (hx : r x U) :
    h.value (y U) (h.value (D.back U) x)=h.value (y V) (h.value (D.back V) x) := by
  have C := D.chart U hu
  have L := D.chart V hv
  have iV := h.IsFunction_of_values C.forward_func (fun a ha => uv _ (h.value_mem C.forward_func ha))
  have xm := h.value_mem C.back_func hx
  rw [←eq]
  unfold factor
  rw [h.compose_value (h.compose_function iV L.back_func) xm,h.compose_value iV xm,C.right_value hx]

include Q in
theorem map_eq_of_restrictions {f g : M} (ff : IsFunction r (h.first H) (h.first Y) f) (gg : IsFunction r (h.first H) (h.first Y) g)
    (eq : ∀ U, Tail (h:=h) H I A U → h.compose (D.inc U) f = h.compose (D.inc U) g) : f = g := by
  apply h.function_ext ff gg
  intro x hx
  let U := Q.point x
  have xm := Q.point_mem x hx
  have hu := Q.point_tail x hx
  have C := D.chart U hu.1
  let v := h.value (D.back U) x
  have vm := h.value_mem C.back_func xm
  have e := congrArg (fun t => h.value t v) (eq U hu)
  change h.value (h.compose (D.inc U) f) (h.value (D.back U) x) = h.value (h.compose (D.inc U) g) (h.value (D.back U) x) at e
  rw [h.compose_value C.forward_func vm,h.compose_value C.forward_func vm,C.right_value xm] at e
  exact e

include Q in
/-- Compatible maps on a tail of induced subgraphs glue to a unique map on H. -/
theorem glue_maps (gH : IsGraph r H) (gY : IsGraph r Y) {y : M → M} (cy : h.ClassMap y)
    (valid : ∀ U, Tail (h:=h) H I A U → IsGraphHom r (D.rep U) Y (y U))
    (compatible : ∀ U, Tail (h:=h) H I A U → ∀ V, Tail (h:=h) H I A V → SubsetOf r U V →
      h.compose (D.factor V (D.inc U)) (y V)=y U) :
    ∃! f, IsGraphHom r H Y f ∧ ∀ U, Tail (h:=h) H I A U → h.compose (D.inc U) f=y U := by
  let atU (U x : M) := h.value (y U) (h.value (D.back U) x)
  let t (x : M) := atU (Q.point x) x
  have ct : h.ClassMap t := (Q.point_class.comp h cy).apply h ((Q.point_class.comp h D.back_class).apply h h.classMap_id)
  obtain ⟨_,f,ft,ev,_⟩ := ct.onSet h (h.first H)
  have local_eq (U x : M) (hu : Tail (h:=h) H I A U) (hx : r x U) : h.value f x=atU U x := by
    have xH := ((mem_smallSubsets h).1 hu.1).1 x hx
    let V := Q.point x
    have hv := Q.point_tail x xH
    let W := h.unionPair U V
    have hw := Q.union_tail hu hv
    have uw : SubsetOf r U W := fun _ m => h.mem_unionPair.2 (Or.inl m)
    have vw : SubsetOf r V W := fun _ m => h.mem_unionPair.2 (Or.inr m)
    exact (ev x xH).trans ((D.eval_agree hv.1 hw.1 vw (compatible V hv W hw vw) (Q.point_mem x xH)).trans
      (D.eval_agree hu.1 hw.1 uw (compatible U hu W hw uw) hx).symm)
  have ff : IsFunction r (h.first H) (h.first Y) f := h.IsFunction_of_values ft (fun x hx => by
    rw [ev x hx]
    exact h.value_mem ((valid _ (Q.point_tail x hx)).values (h:=h)).1 (h.value_mem (D.chart _ (Q.point_tail x hx).1).back_func (Q.point_mem x hx)))
  have gf : IsGraphHom r H Y f := by
    apply IsGraphHom.of_values gH gY ff
    intro x z edge hx hz
    let U := h.unionPair (Q.point x) (Q.point z)
    have hu := Q.union_tail (Q.point_tail x hx) (Q.point_tail z hz)
    have xu : r x U := h.mem_unionPair.2 (Or.inl (Q.point_mem x hx))
    have zu : r z U := h.mem_unionPair.2 (Or.inr (Q.point_mem z hz))
    have C := D.chart U hu.1
    have e := (C.back.values (h:=h)).2 x z ((induced_edge h).2 ⟨edge,xu,zu⟩) (by simpa using xu) (by simpa using zu)
    rw [local_eq U x hu xu,local_eq U z hu zu]
    exact ((valid _ hu).values (h:=h)).2 _ _ e (h.value_mem C.back_func xu) (h.value_mem C.back_func zu)
  have inc (U : M) (hu : Tail (h:=h) H I A U) : h.compose (D.inc U) f = y U := by
    have C := D.chart U hu.1
    have iH := h.IsFunction_of_values C.forward_func (fun x hx => ((mem_smallSubsets h).1 hu.1).1 _ (h.value_mem C.forward_func hx))
    apply h.function_ext (h.compose_function iH ff) ((valid _ hu).values (h:=h)).1
    intro x hx
    rw [h.compose_value iH hx,local_eq U _ hu (h.value_mem C.forward_func hx)]
    exact congrArg (h.value (y U)) (C.left_value hx)
  exact ⟨f,⟨gf,inc⟩,fun g ⟨gg,ge⟩ => D.map_eq_of_restrictions Q (gg.values (h:=h)).1 ff (fun U hu => (ge U hu).trans (inc U hu).symm)⟩

include Q in
theorem injective_of_local {f : M} (gf : IsGraphHom r H Y f)
    (component : ∀ U, Tail (h:=h) H I A U → Injection h (h.first (D.rep U)) (h.first Y) (h.compose (D.inc U) f)) :
    Injection h (h.first H) (h.first Y) f := by
  refine ⟨(gf.values (h:=h)).1,?_⟩
  intro x hx z hz e
  let U := h.unionPair (Q.point x) (Q.point z)
  have hu := Q.union_tail (Q.point_tail x hx) (Q.point_tail z hz)
  have xu : r x U := h.mem_unionPair.2 (Or.inl (Q.point_mem x hx))
  have zu : r z U := h.mem_unionPair.2 (Or.inr (Q.point_mem z hz))
  have C := D.chart U hu.1
  have xx := h.value_mem C.back_func xu
  have zz := h.value_mem C.back_func zu
  have eq := (component U hu).inj _ xx _ zz (by rw [h.compose_value C.forward_func xx,h.compose_value C.forward_func zz,C.right_value xu,C.right_value zu];exact e)
  exact (C.right_value xu).symm.trans ((congrArg (h.value (D.inc U)) eq).trans (C.right_value zu))

end
end Cotorsion.GBC.BoundedGraph.Charts
