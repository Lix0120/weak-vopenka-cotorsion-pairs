import WvpCpc.GraphGroups.Realization
import WvpCpc.Tower.CountableGraphs
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Basic

namespace Cotorsion
open CategoryTheory CategoryTheory.Category
open scoped Cardinal
universe u

/-- Countable graphs coded on subsets of ℕ. -/
structure CountableGraph where
  vertices : Set ℕ
  edges : Set (ℕ × ℕ)

namespace CountableGraph

abbrev adj (X : CountableGraph) (a b : X.vertices) := (a.1,b.1) ∈ X.edges

instance : SmallCategory CountableGraph where
  Hom X Y := X.adj →r Y.adj
  id X := RelHom.id X.adj
  comp f g := g.comp f

private def hom {X Y : CountableGraph} (f : X ⟶ Y) : X.adj →r Y.adj := f
private def largeHom {X Y : DirectedGraph.{u}} (f : X ⟶ Y) : X.graph.Adj →r Y.graph.Adj := f

/-- The inclusion of coded countable graphs into the category of directed graphs in universe u. -/
def inclusion : CountableGraph ⥤ DirectedGraph.{u} where
  obj X := ⟨ULift.{u} X.vertices,⟨fun a b => X.adj a.down b.down⟩⟩
  map f := ⟨fun x => ⟨hom f x.down⟩,fun h => (hom f).map_rel h⟩

instance : inclusion.{u}.Full where
  map_surjective {X Y} f := by
    let g : X ⟶ Y := ⟨fun x => (largeHom f (ULift.up x)).down,fun h => (largeHom f).map_rel h⟩
    exact ⟨g,RelHom.ext fun _ => rfl⟩

instance : inclusion.{u}.Faithful where
  map_injective {X Y} {_ _} h := RelHom.ext fun x =>
    congrArg (fun k : inclusion.obj X ⟶ inclusion.obj Y => (largeHom k (ULift.up x)).down) h

/-- Every countable graph is isomorphic to a coded countable graph. -/
theorem exists_iso (X : DirectedGraph.{u}) [Countable X.Vertex] :
    ∃ U : CountableGraph, Nonempty (inclusion.obj U ≅ X) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat X.Vertex
  let e := Equiv.ofInjective f hf
  let U : CountableGraph := ⟨Set.range f, fun p => ∃ (ha : p.1 ∈ Set.range f) (hb : p.2 ∈ Set.range f),
    X.graph.Adj (e.symm ⟨p.1,ha⟩) (e.symm ⟨p.2,hb⟩)⟩
  let a : inclusion.obj U ⟶ X := ⟨fun x => e.symm x.down,fun ⟨_,_,h⟩ => h⟩
  let b : X ⟶ inclusion.obj U := ⟨fun x => ⟨e x⟩, fun {x y} h => ⟨(e x).2,(e y).2,by simpa using h⟩⟩
  refine ⟨U,⟨⟨a,b,?_,?_⟩⟩⟩
  · apply RelHom.ext
    intro x
    exact congrArg ULift.up (e.apply_symm_apply x.down)
  · exact RelHom.ext fun x => e.symm_apply_apply x

private theorem mk_le_continuum : Cardinal.mk CountableGraph ≤ 𝔠 := by
  let f := fun X : CountableGraph => (X.vertices,X.edges)
  have hf : Function.Injective f := by rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl
  apply (Cardinal.mk_le_of_injective hf).trans
  simp [Cardinal.mk_prod,Cardinal.mk_set]

private noncomputable def arrowCode (a : CategoryRing.Arrow CountableGraph) :
    CountableGraph × CountableGraph × (ℕ → ℕ) := by
  classical
  exact (a.src,a.tgt,fun n => if h : n ∈ a.src.vertices then (hom a.hom ⟨n,h⟩).val else 0)

private theorem arrowCode_injective : Function.Injective arrowCode := by
  classical
  rintro ⟨X,Y,f⟩ ⟨U,V,g⟩ h
  obtain rfl : X = U := congrArg Prod.fst h
  obtain rfl : Y = V := congrArg (fun x => x.2.1) h
  suffices f = g by subst g; rfl
  apply RelHom.ext
  intro n
  apply Subtype.ext
  simpa [arrowCode,n.2] using congrArg (fun x => x.2.2 n.val) h

/-- The arrow set of the countable graph category has cardinality at most continuum. -/
theorem mk_arrows_le_continuum : Cardinal.mk (CategoryRing.Arrow CountableGraph) ≤ 𝔠 := by
  apply (Cardinal.mk_le_of_injective arrowCode_injective).trans
  rw [Cardinal.mk_prod, Cardinal.mk_prod,Cardinal.mk_arrow]
  simpa using mul_le_mul' mk_le_continuum (mul_le_mul' mk_le_continuum (le_refl 𝔠))

/-- The additive group of the category ring is free. -/
theorem categoryRing_free : Module.Free ℤ (CategoryRing.ring CountableGraph) :=
  Module.Free.of_equiv (((FreeAbelianGroup.equivFinsupp _).symm.trans
    (CategoryRing.additiveEquiv CountableGraph)).toIntLinearEquiv)

/-- The countable-graph category ring has cardinality at most continuum. -/
theorem mk_categoryRing_le_continuum : Cardinal.mk (CategoryRing.ring CountableGraph) ≤ 𝔠 := by
  let e := (CategoryRing.additiveEquiv CountableGraph).symm.trans
    (FreeAbelianGroup.equivFinsupp _)
  rw [e.toEquiv.cardinal_eq, Cardinal.mk_finsupp_of_infinite', Cardinal.mk_option]
  apply max_le
  · calc
      _ ≤ 𝔠 + 1 := add_le_add_right mk_arrows_le_continuum _
      _ = 𝔠 := Cardinal.continuum_add_nat 1
  · simpa using Cardinal.aleph0_le_continuum

end CountableGraph
end Cotorsion
