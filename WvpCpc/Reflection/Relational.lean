import WvpCpc.Tower.Graph
import Mathlib.Data.Countable.Basic

namespace Cotorsion
open CategoryTheory
universe u v

/-- Structures on a set in a fixed finitary relational language. -/
structure RelStructure {S : Type v} (arity : S → ℕ) where
  Carrier : Type u
  rel : ∀ s, (Fin (arity s) → Carrier) → Prop

namespace RelStructure
variable {S : Type v} {arity : S → ℕ}

structure Hom (X Y : RelStructure.{u} arity) where
  toFun : X.Carrier → Y.Carrier
  preserve : ∀ s t, X.rel s t → Y.rel s (toFun ∘ t)

@[ext] theorem Hom.ext {X Y : RelStructure.{u} arity} {f g : Hom X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Category.{u} (RelStructure.{u} arity) where
  Hom := Hom
  id X := ⟨id,fun _ _ h => h⟩
  comp f g := ⟨g.toFun ∘ f.toFun,fun s t h => g.preserve s _ (f.preserve s t h)⟩

end RelStructure

/-- A directed graph with countably many colors and three levels. Every arrow increases level. -/
structure ColoredGraph where
  Vertex : Type u
  adj : Vertex → Vertex → Prop
  color : Vertex → ℕ
  level : Vertex → Fin 3
  increasing : ∀ {x y}, adj x y → level x < level y

namespace ColoredGraph
structure Hom (X Y : ColoredGraph.{u}) where
  toFun : X.Vertex → Y.Vertex
  map_rel : ∀ {a b}, X.adj a b → Y.adj (toFun a) (toFun b)
  map_color : ∀ a, Y.color (toFun a) = X.color a

@[ext] theorem Hom.ext {X Y : ColoredGraph.{u}} {f g : Hom X Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Category.{u} ColoredGraph.{u} where
  Hom := Hom
  id _ := ⟨id,fun h => h,fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun,fun h => g.map_rel (f.map_rel h),fun a => (g.map_color _).trans (f.map_color a)⟩

end ColoredGraph
end Cotorsion
