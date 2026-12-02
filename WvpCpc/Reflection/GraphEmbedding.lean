import WvpCpc.Reflection.Incidence
import WvpCpc.Reflection.Cycles

/-! A full embedding of finitary relational structures of countable signature into directed graphs.
The incidence graph records each true tuple and its entries. Directed cycles of distinct
prime lengths distinguish the colors of the incidence graph. -/

namespace Cotorsion.ColoredGraph

open CategoryTheory
universe u

private def cycleNumber {X : ColoredGraph.{u}} : VertexWithCycles X → ℕ
  | .data _ => 0
  | .cycle n _ => n

private theorem cycle_out {X : ColoredGraph.{u}} {m} {j : ZMod (cycleLength m)} {w}
    (h : CycleEdge X (.cycle m j) w) :
    w = .cycle m (j+1) ∨ (m = 0 ∧ j = 0 ∧ ∃ n, w = .cycle (n+1) 0) := by
  cases h with
  | step => exact .inl rfl
  | bridge n => exact .inr ⟨rfl,rfl,n,rfl⟩

private theorem data_out {X : ColoredGraph.{u}} {x : X.Vertex} {w} (h : CycleEdge X (.data x) w) :
    (∃ y, w = .data y ∧ X.adj x y) ∨ w = .cycle 0 0 ∨ w = .cycle (X.color x+1) 0 := by
  cases h with
  | graph h => exact .inl ⟨_,rfl,h⟩
  | base => exact .inr (.inl rfl)
  | label => exact .inr (.inr rfl)

private theorem cycle_not_data {X : ColoredGraph.{u}} {m} {j : ZMod (cycleLength m)} {c : ℕ}
    (hb : CycleEdge X (.cycle m j) (.cycle 0 0))
    (hl : CycleEdge X (.cycle m j) (.cycle (c+1) 0)) : False := by
  rcases cycle_out hb with e | ⟨_,_,n,hn⟩
  · obtain rfl : 0 = m := congrArg cycleNumber e
    rcases cycle_out hl with h | ⟨_,rfl,_⟩
    · exact Nat.succ_ne_zero c (congrArg cycleNumber h)
    · have h : (0 : ZMod (cycleLength 0)) = 0+1 := by injection e
      simp at h
  · exact Nat.succ_ne_zero n (congrArg cycleNumber hn).symm

private theorem maps_data {X Y : ColoredGraph.{u}} (f : withCycles X ⟶ withCycles Y) (x : X.Vertex) :
    ∃ y, action f (.data x) = .data y ∧ Y.color y = X.color x := by
  have hb := action_edge f (CycleEdge.base x)
  have hl := action_edge f (CycleEdge.label x)
  rw [fixes_cycles] at hb hl
  cases e : action f (.data x) with
  | data y =>
    rw [e] at hl
    refine ⟨y,rfl,?_⟩
    rcases data_out hl with ⟨_,he,_⟩ | he | he
    · contradiction
    · exact (Nat.succ_ne_zero _ (congrArg cycleNumber he)).elim
    · exact (Nat.succ.inj (congrArg cycleNumber he)).symm
  | cycle m j => exact (cycle_not_data (e ▸ hb) (e ▸ hl)).elim

private def mapVertex {X Y : ColoredGraph.{u}} (f : Hom X Y) : VertexWithCycles X → VertexWithCycles Y
  | .data a => .data (f.toFun a)
  | .cycle n j => .cycle n j

def toGraph : ColoredGraph.{u} ⥤ DirectedGraph.{u} where
  obj := withCycles
  map f := ⟨mapVertex f, fun h => by
    cases h with
    | graph h => exact .graph (f.map_rel h)
    | step n j => exact .step n j
    | bridge n => exact .bridge n
    | base a => exact .base (f.toFun a)
    | label a =>
      change CycleEdge _ (.data (f.toFun a)) (.cycle (_+1) 0)
      rw [← f.map_color a]
      exact .label (f.toFun a)⟩
  map_id X := RelHom.ext (by intro x; cases x <;> rfl)
  map_comp f g := RelHom.ext (by intro x; cases x <;> rfl)

instance : toGraph.{u}.Full where
  map_surjective {X Y} f := by
    choose g hg hc using maps_data f
    have hr {a b} (h : X.adj a b) : Y.adj (g a) (g b) := by
      have he := action_edge f (CycleEdge.graph h)
      rw [hg,hg] at he
      exact (by cases he; assumption)
    let G : Hom X Y := ⟨g,hr,hc⟩
    refine ⟨G,RelHom.ext (fun v => ?_)⟩
    cases v with
    | data a => exact (hg a).symm
    | cycle m j => exact (fixes_cycles f m j).symm

instance : toGraph.{u}.Faithful where
  map_injective {X Y _ _} h := Hom.ext fun x =>
    VertexWithCycles.data.inj (congrArg (fun f : withCycles X ⟶ withCycles Y => action f (.data x)) h)

end Cotorsion.ColoredGraph

namespace Cotorsion.RelStructure

open CategoryTheory
universe u

/-- The full embedding into directed graphs for a countable finitary relational signature. -/
noncomputable def toGraphs {S : Type} [Countable S] (arity : S → ℕ) :
    RelStructure.{u} arity ⥤ DirectedGraph.{u} := incidence arity ⋙ ColoredGraph.toGraph

instance {S : Type} [Countable S] {arity : S → ℕ} : (toGraphs.{u} arity).Full :=
  inferInstanceAs (incidence arity ⋙ ColoredGraph.toGraph).Full

instance {S : Type} [Countable S] {arity : S → ℕ} : (toGraphs.{u} arity).Faithful :=
  inferInstanceAs (incidence arity ⋙ ColoredGraph.toGraph).Faithful

theorem toGraphs_bijective {S : Type} [Countable S] (arity : S → ℕ) (X Y : RelStructure.{u} arity) :
    Function.Bijective ((toGraphs arity).map : (X ⟶ Y) → _) :=
  ⟨(toGraphs arity).map_injective,(toGraphs arity).map_surjective⟩

end Cotorsion.RelStructure
