import WvpCpc.Wilson.PStructure
import WvpCpc.Reflection.GraphEmbedding
import WvpCpc.Wilson.Stages
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Fin.VecNotation

namespace Cotorsion.Wilson
open CategoryTheory
universe u

/-- A countable relational signature for Wilson's pointed P-structures. -/
inductive Symbol where
  | inter
  | compl
  | level (n : ℕ)
  | wf
  | pull (n m : ℕ) (π : Fin m → Fin n)
  | bounded (n : ℕ)
  | point
deriving Countable

abbrev arity : Symbol → ℕ
  | .inter => 3
  | .compl | .pull .. | .bounded _ => 2
  | .level _ | .wf | .point => 1

def relational (P : PStructure.{u}) : RelStructure.{u} arity where
  Carrier := Set (Word P.X)
  rel
    | .inter, v => v 2 = v 0 ∩ v 1
    | .compl, v => v 1 = (v 0)ᶜ
    | .level n, v => v 0 = level P.X n
    | .wf, v => WF (v 0)
    | .pull _ m π, v => v 0 ⊆ level P.X m ∧ v 1 = pull π (v 0)
    | .bounded n, v => v 0 ⊆ level P.X (n+1) ∧ v 1 = bounded P.E n (v 0)
    | .point, v => v 0 = words P.point

private def mapRel {P Q : PStructure.{u}} (f : Hom P Q) : RelStructure.Hom (relational P) (relational Q) where
  toFun := f.map
  preserve s v hv := by
    cases s with
    | inter => exact (congrArg f.map hv).trans (f.inter _ _)
    | compl => exact (congrArg f.map hv).trans (f.compl _)
    | level n => exact (congrArg f.map hv).trans (f.level _)
    | wf => exact f.wf _ hv
    | point => exact (congrArg f.map hv).trans f.point
    | pull n m π => exact ⟨f.level _ ▸ f.monotone hv.1,(congrArg f.map hv.2).trans (f.pull _ _ hv.1)⟩
    | bounded n => exact ⟨f.level _ ▸ f.monotone hv.1,(congrArg f.map hv.2).trans (f.bounded _ _ hv.1)⟩

private def fromRel {P Q : PStructure.{u}} (f : RelStructure.Hom (relational P) (relational Q)) : Hom P Q where
  map := f.toFun
  inter A B := f.preserve .inter ![A,B,(A ∩ B : Set (Word P.X))] rfl
  compl A := f.preserve .compl ![A,(Aᶜ : Set (Word P.X))] rfl
  level n := f.preserve (.level n) ![level P.X n] rfl
  wf A h := f.preserve .wf ![A] h
  pull {n m} π A ha := (f.preserve (.pull n m π) ![A,pull π A] ⟨ha,rfl⟩).2
  bounded n A ha := (f.preserve (.bounded n) ![A,bounded P.E n A] ⟨ha,rfl⟩).2
  point := f.preserve .point ![words P.point] rfl

/-- The relational presentation of Wilson's pointed P-structures. -/
def relationalFunctor : PStructure.{u} ⥤ RelStructure.{u} arity where
  obj := relational
  map f := mapRel f

instance : relationalFunctor.{u}.Full where
  map_surjective f := ⟨fromRel f,RelStructure.Hom.ext (fun _ => rfl)⟩

instance : relationalFunctor.{u}.Faithful where
  map_injective h := Hom.ext (congrArg (fun k => k.toFun) h)

/-- The full embedding of Wilson's structures in directed graphs. -/
noncomputable def graphFunctor : PStructure.{u} ⥤ DirectedGraph.{u} :=
  relationalFunctor ⋙ RelStructure.toGraphs arity

instance : graphFunctor.{u}.Full := inferInstanceAs (relationalFunctor ⋙ RelStructure.toGraphs arity).Full
instance : graphFunctor.{u}.Faithful := inferInstanceAs (relationalFunctor ⋙ RelStructure.toGraphs arity).Faithful

/-- Under weak Vopěnka's principle every reverse ordinal diagram of P-structures
has a morphism outside the image of the diagram. -/
theorem exists_nontrivial (wvp : WeakVopenka.{u}) (F : (Ordinal.{u})ᵒᵖ ⥤ PStructure.{u}) :
    ∃ (i j : (Ordinal.{u})ᵒᵖ) (h : F.obj i ⟶ F.obj j), ∀ k : i ⟶ j, F.map k ≠ h := by
  classical
  by_contra! he
  letI : F.Full := ⟨fun {i j} h => he i j h⟩
  letI : F.Faithful := ⟨fun {_ _ _ _} _ => Subsingleton.elim _ _⟩
  exact wvp ⟨F ⋙ graphFunctor,inferInstance,inferInstance⟩

end Cotorsion.Wilson
