import WvpCpc.Tower.Ordinal
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.GroupTheory.FreeAbelianGroup

namespace Cotorsion

open CategoryTheory Opposite Order
universe u

/-- Directed graphs and relation-preserving functions. -/
structure DirectedGraph where
  Vertex : Type u
  graph : Digraph Vertex

instance : Category.{u} DirectedGraph.{u} where
  Hom G H := G.graph.Adj →r H.graph.Adj
  id G := RelHom.id G.graph.Adj
  comp f g := g.comp f

/-- The graph formulation of weak Vopěnka's principle relative to `Type u`. -/
def WeakVopenka : Prop :=
  ¬ ∃ F : (Ordinal.{u})ᵒᵖ ⥤ DirectedGraph.{u}, F.Full ∧ F.Faithful

/-- Statement (3) of Theorem 1.1, relative to the ordinal and module universe `u`. -/
def AbelianTowerHasSection : Prop :=
  ∀ (A : Ordinal.{u} → Type u) [∀ α, AddCommGroup (A α)] [∀ α, Module ℤᵐᵒᵖ (A α)]
    (T : InverseSystem ℤᵐᵒᵖ A),
    (∀ lam : Ordinal.{u}, IsSuccLimit lam → Function.Bijective (T.toOrdinalLimit lam)) →
    ∃ (α : Ordinal.{u}) (s : A α →ₗ[ℤᵐᵒᵖ] A (succ α)), (T.map (le_succ α)).comp s = LinearMap.id

/-- Przeździecki, Theorem 3.14: the canonical additive extension of `F.map`
is bijective on every hom group.
[Adv. Math. 257 (2014)](https://www.sciencedirect.com/science/article/pii/S0001870814000784). -/
def AlmostFull (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ) : Prop :=
  ∀ (X Y : DirectedGraph.{u}), Function.Bijective (FreeAbelianGroup.lift
    (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)))

namespace AlmostFull
variable {F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ} (γ : AlmostFull F)
include γ

/-- A graph arrow has nonzero image under the functor. -/
theorem map_ne_zero {X Y : DirectedGraph.{u}} (f : X ⟶ Y) : F.map f ≠ 0 := by
  intro h
  apply FreeAbelianGroup.of_ne_zero f
  apply (γ X Y).injective
  simpa using h

/-- An empty graph hom-set gives a zero group of homomorphisms. -/
theorem hom_eq_zero {X Y : DirectedGraph.{u}} [IsEmpty (X ⟶ Y)] (f : F.obj X ⟶ F.obj Y) :
    f = 0 := by
  obtain ⟨z,rfl⟩ := (γ X Y).surjective f
  rw [Subsingleton.elim z 0, map_zero]

end AlmostFull

namespace InverseSystem
variable (F : (Ordinal.{u})ᵒᵖ ⥤ ModuleCat.{u} ℤᵐᵒᵖ)

/-- An ordinal diagram of abelian groups is an inverse system of right ℤ-modules. -/
def ofOrdinalFunctor : InverseSystem ℤᵐᵒᵖ (fun α : Ordinal.{u} => ↥(F.obj (op α))) where
  map h := (F.map (homOfLE h).op).hom
  map_self α := congrArg ModuleCat.Hom.hom (F.map_id (op α))
  map_comp h k := congrArg ModuleCat.Hom.hom (F.map_comp (homOfLE k).op (homOfLE h).op).symm

end InverseSystem

/-- Theorem 1.1 (3) ⇒ (1), given the graph-to-group realization from
Przeździecki's Theorem 3.14. -/
theorem weakVopenka_of_abelianTowerHasSection
    (F : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ) (γ : AlmostFull F)
    (h : AbelianTowerHasSection.{u}) : WeakVopenka.{u} := by
  rintro ⟨G,hG,_⟩
  let T := InverseSystem.ofOrdinalFunctor (G ⋙ F)
  obtain ⟨α,s,hs⟩ := h T.ordinalStage T.ordinalTower T.ordinalTower_continuous
  apply T.ordinalTower_no_section α _ _ ⟨s,hs⟩
  · intro eq
    apply γ.map_ne_zero (G.map (homOfLE (Ordinal.zero_le α)).op)
    exact ModuleCat.hom_ext eq
  · intro f
    letI : IsEmpty (G.obj (op α) ⟶ G.obj (op (succ α))) :=
      ⟨fun k => (not_le_of_gt (lt_succ α)) (le_of_op_hom (G.preimage k))⟩
    exact congrArg ModuleCat.Hom.hom (γ.hom_eq_zero (ModuleCat.ofHom f))

end Cotorsion
