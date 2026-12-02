import WvpCpc.GBC.GraphSkeleton
import WvpCpc.GBC.InjectiveGraphCategory

namespace Cotorsion.GBC.BoundedGraph
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

def inducedGraph (H U : M) := h.opair U (h.interSet (h.second H) (h.product U U))

@[simp] theorem induced_vertices (H U : M) : h.first (inducedGraph h H U) = U := h.first_pair ..

theorem inducedGraph_class {H U : M → M} (cH : h.ClassMap H) (cU : h.ClassMap U) :
    h.ClassMap (fun z => inducedGraph h (H z) (U z)) :=
  cU.pair h (h.classMap_interSet (cH.comp h h.classMap_second) (h.classMap_product cU cU))

theorem induced_graph (H U : M) : IsGraph r (inducedGraph h H U) := by
  refine ⟨_,_,h.ordered_iff.2 rfl,fun t ht => ?_⟩
  obtain ⟨x,hx,y,hy,e⟩ := h.mem_product.1 (h.mem_interSet.1 ht).2
  exact ⟨_,_,hx,hy,h.ordered_iff.2 e⟩

theorem induced_edge {H U a b : M} : GraphEntry r (h.second (inducedGraph h H U)) a b ↔
    GraphEntry r (h.second H) a b ∧ r a U ∧ r b U := by
  simp only [inducedGraph,h.second_pair,h.graphEntry_iff,h.mem_interSet,h.pair_mem_product]

theorem induced_inclusion {H U : M} (gg : IsGraph r H) (sub : SubsetOf r U (h.first H)) :
    r (h.identity U) (graphInjections h (inducedGraph h H U) H) := by
  have ff := h.IsFunction_of_values (h.identity_function U) (fun x hx => sub _ (h.value_mem (h.identity_function U) hx))
  have f : IsFunction r (h.first (inducedGraph h H U)) (h.first H) (h.identity U) := by simpa using ff
  refine (mem_graphInjections h).2 ⟨IsGraphHom.of_values (induced_graph h H U) gg f ?_,f,?_⟩
  · intro a b e ha hb
    rw [h.identity_value ((induced_vertices h H U) ▸ ha),h.identity_value ((induced_vertices h H U) ▸ hb)]
    exact ((induced_edge h).1 e).1
  · intro a ha b hb e
    simpa only [h.identity_value ((induced_vertices h H U) ▸ ha),h.identity_value ((induced_vertices h H U) ▸ hb)] using e

theorem map_to_induced {G H U f : M} (gg : IsGraph r G) (ff : r f (graphInjections h G H))
    (inside : ∀ x, r x (h.first G) → r (h.value f x) U) :
    r f (graphInjections h G (inducedGraph h H U)) := by
  obtain ⟨fg,fi⟩ := (mem_graphInjections h).1 ff
  have F : IsFunction r (h.first G) (h.first (inducedGraph h H U)) f := by simpa using h.IsFunction_of_values fi.func inside
  refine (mem_graphInjections h).2 ⟨IsGraphHom.of_values gg (induced_graph h H U) F ?_,F,fi.inj⟩
  intro a b e ha hb
  exact (induced_edge h).2 ⟨(fg.values (h:=h)).2 _ _ e ha hb,inside _ ha,inside _ hb⟩

private theorem small_class (I : M) : {U | ∃ f, Injection h U I f} ∈ classes := by
  let C := {p | Injection h (h.first p) I (h.second p)}
  have cc : C ∈ classes := ModelOps.injection_class h h.classMap_first (h.classMap_const I) h.classMap_second
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := .ex 2 (.pred 0 (.pair (v 0) (v 2)))
  have d := h.formula_class φ (K:=fun _ => C) (fun _ => cc) (n:=1) (fun _ => id) (fun _ => h.classMap_id)
  convert d using 1
  ext t
  simp [φ,C,v,SetFormula.interpret,SetTerm.interpret,Function.update]

/-- The internal set of subsets of the vertices of H of size at most |I|. -/
def smallSubsets (H I : M) := (h.separation _ (small_class h I) (h.powerSet (h.first H))).choose

theorem mem_smallSubsets {H I U : M} : r U (smallSubsets h H I) ↔
    SubsetOf r U (h.first H) ∧ ∃ f, Injection h U I f := by
  simpa only [smallSubsets,h.mem_powerSet,Set.mem_setOf_eq] using
    (h.separation _ (small_class h I) (h.powerSet (h.first H))).choose_spec U

/-- The image of an injection with domain in the skeleton is a stage of the inverse system. -/
theorem range_small {G H I f : M} (g : r G (objects h I)) (ff : r f (graphInjections h G H)) :
    r (h.range f) (smallSubsets h H I) := by
  have F := ((mem_graphInjections h).1 ff).2
  let c := (h.classMap_const f).apply h h.classMap_id
  have rng (y : M) : r y (h.range f) ↔ ∃ x, r x (h.first G) ∧ h.value f x=y := by
    constructor
    · intro yR
      obtain ⟨x,e⟩ := h.mem_range.1 yR
      obtain ⟨a,b,ha,_,pair⟩ := F.func.1 _ (h.graphEntry_iff.1 e)
      obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 pair)
      exact ⟨_,ha,h.value_eq_of_entry F.func ha e⟩
    · rintro ⟨x,hx,rfl⟩
      exact h.mem_range.2 ⟨x,h.entry_value F.func hx⟩
  obtain ⟨inv,ci,valid⟩ := ModelOps.partial_inverse h c (h.first G)
  have ev (y : M) (hy : r y (h.range f)) := valid y ((rng y).1 hy)
  obtain ⟨_,t,ft,et,_⟩ := ci.onSet h (h.range f)
  refine (mem_smallSubsets h).2 ⟨?_,t,h.IsFunction_of_values ft (fun y hy => (et _ hy).symm ▸ vertices h g _ (ev y hy).1),?_⟩
  · rintro y hy
    obtain ⟨x,hx,rfl⟩ := (rng y).1 hy
    exact h.value_mem F.func hx
  · intro a ha b hb e
    exact (ev a ha).2.symm.trans ((congrArg (h.value f) ((et _ ha).symm.trans (e.trans (et _ hb)))).trans (ev b hb).2)

end
end Cotorsion.GBC.BoundedGraph
