import WvpCpc.GBC.GraphHomSets
import WvpCpc.GBC.WilsonJonsson

namespace Cotorsion.GBC
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

private theorem injection_test :
    {z | Injection h (h.first (h.first (h.first z))) (h.first (h.second (h.first z))) (h.second z)} ∈ classes :=
  ModelOps.injection_class h ((h.classMap_first.comp h h.classMap_first).comp h h.classMap_first)
    ((h.classMap_first.comp h h.classMap_second).comp h h.classMap_first) h.classMap_second

def graphInjections (X Y : M) :=
  h.classSection (injection_test h) (h.opair X Y) (graphHoms h X Y)

@[simp] theorem mem_graphInjections {X Y f : M} : r f (graphInjections h X Y) ↔
    IsGraphHom r X Y f ∧ Injection h (h.first X) (h.first Y) f := by
  simp [graphInjections,h.mem_classSection]

theorem classMap_graphInjections {X Y : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) :
    h.ClassMap (fun z => graphInjections h (X z) (Y z)) :=
  h.classMap_classSection _ (cx.pair h cy) (classMap_graphHoms h cx cy)

theorem graphInjection_id {X : M} (gx : IsGraph r X) : r (h.identity (h.first X)) (graphInjections h X X) := by
  refine (mem_graphInjections h).2 ⟨IsGraphHom.id X gx,h.identity_function _,?_⟩
  intro x hx y hy e
  simpa only [h.identity_value hx,h.identity_value hy] using e

theorem graphInjection_comp {X Y Z f g : M} (gx : IsGraph r X) (gz : IsGraph r Z)
    (ff : r f (graphInjections h X Y)) (gg : r g (graphInjections h Y Z)) :
    r (h.compose f g) (graphInjections h X Z) := by
  obtain ⟨pf,fi⟩ := (mem_graphInjections h).1 ff
  obtain ⟨pg,gi⟩ := (mem_graphInjections h).1 gg
  refine (mem_graphInjections h).2 ⟨IsGraphHom.comp gx gz pf pg,h.compose_function fi.func gi.func,?_⟩
  intro x hx y hy e
  rw [h.compose_value fi.func hx,h.compose_value fi.func hy] at e
  exact fi.inj x hx y hy (gi.inj _ (h.value_mem fi.func hx) _ (h.value_mem fi.func hy) e)

def completeGraph (X : M) := h.opair X (h.product X X)

theorem isGraph_completeGraph (X : M) : IsGraph r (completeGraph h X) := by
  refine ⟨X,h.product X X,h.ordered_iff.2 rfl,fun p hp => ?_⟩
  obtain ⟨a,ha,b,hb,e⟩ := h.mem_product.1 hp
  exact ⟨a,b,ha,hb,h.ordered_iff.2 e⟩

theorem graphInjection_completeGraph {G X : M} (gg : IsGraph r G) (sub : SubsetOf r (h.first G) X) :
    r (h.identity (h.first G)) (graphInjections h G (completeGraph h X)) := by
  have fs := h.identity_function (h.first G)
  have finj := ((mem_graphInjections h).1 (graphInjection_id h gg)).2
  have inc : IsFunction r (h.first G) (h.first (completeGraph h X)) (h.identity (h.first G)) := by
    simpa only [completeGraph,h.first_pair] using h.IsFunction_of_values fs (fun y hy => sub _ (h.value_mem fs hy))
  refine (mem_graphInjections h).2 ⟨IsGraphHom.of_values gg (isGraph_completeGraph h X) inc ?_,inc,finj.inj⟩
  intro a b _ ha hb
  simpa only [completeGraph,h.second_pair,h.graphEntry_iff,h.identity_value ha,h.identity_value hb]
    using h.pair_mem_product.2 ⟨sub a ha,sub b hb⟩

end
end Cotorsion.GBC
