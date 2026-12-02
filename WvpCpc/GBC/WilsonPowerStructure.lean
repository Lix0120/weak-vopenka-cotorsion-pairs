import WvpCpc.GBC.ClassSeparation
import WvpCpc.GBC.WilsonCollapse

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

namespace Word
private def PullTest : Set M := {z | r (h.compose (h.first (h.first z)) (h.second z)) (h.second (h.first z))}
private theorem pullTest_class : PullTest h ∈ classes :=
  (h.classMap_compose (h.classMap_first.comp h h.classMap_first) h.classMap_second).membership h (h.classMap_first.comp h h.classMap_second)

/-- The inverse image under the coordinate map π : m → n. -/
def pull (X n π A : M) := h.classSection (pullTest_class h) (h.opair π A) (h.functions n X)

theorem mem_pull {X n π A s : M} : r s (pull h X n π A) ↔ IsFunction r n X s ∧ r (h.compose π s) A := by
  simp [pull,h.mem_classSection,h.mem_functions,PullTest]

theorem pull_class {X n π A : M → M} (cX : h.ClassMap X) (cn : h.ClassMap n) (cπ : h.ClassMap π) (cA : h.ClassMap A) :
    h.ClassMap (fun i => pull h (X i) (n i) (π i) (A i)) :=
  h.classMap_classSection _ (cπ.pair h cA) (ModelOps.classMap_functions h cn cX)

def Prefix (h : Model r classes) (n t s : M) := ∀ i, r i n → h.value t i = h.value s i

private def BoundTest : Set M := {z | ∃ n A s, z = h.opair (h.opair n A) s ∧
  ∃ t, r t A ∧ Prefix h n t s ∧ r (h.value t n) (h.value s n)}

private theorem boundTest_class : BoundTest h ∈ classes := by
  let w := Expr.var (A := ℕ)
  let φ : SetFormula 0 := .ex 1 (.ex 2 (.ex 3 (.conj (.eq (w 0) (.pair (.pair (w 1) (w 2)) (w 3)))
    (.exIn 4 (w 2) (.conj (.allIn 5 (w 1) (.eq (.app (w 4) (w 5)) (.app (w 3) (w 5)))) (.mem (.app (w 4) (w 1)) (.app (w 3) (w 1))))))))
  have H := SetFormula.comprehension h Fin.elim0 φ (fun _ => Expr.var (0 : Fin 1)) Fin.elim0 (fun i => Fin.elim0 i)
  have e : {x | φ.interpret h Fin.elim0 (fun i => SetTerm.interpret h (Expr.var (0 : Fin 1)) (Fin.cons x Fin.elim0))} = BoundTest h := by
    ext s
    simp [φ,SetFormula.interpret,SetFormula.exIn,SetFormula.allIn,SetTerm.interpret,Function.update,w,BoundTest,Prefix]
  exact e ▸ H

/-- Wilson's bounded projection on the last coordinate of a word. -/
def bounded (X n A : M) := h.classSection (boundTest_class h) (h.opair n A) (h.functions (h.successor n) X)

theorem mem_bounded {X n A s : M} : r s (bounded h X n A) ↔ IsFunction r (h.successor n) X s ∧
    ∃ t, r t A ∧ Prefix h n t s ∧ r (h.value t n) (h.value s n) := by
  rw [bounded,h.mem_classSection,h.mem_functions]
  refine and_congr_right fun _ => ⟨?_,fun w => ⟨n,A,s,rfl,w⟩⟩
  rintro ⟨k,B,t,e,W⟩
  obtain ⟨ee,et⟩ := h.opair_inj e
  subst t
  obtain ⟨rfl,rfl⟩ := h.opair_inj ee
  exact W

theorem bounded_class {X n A : M → M} (cX : h.ClassMap X) (cn : h.ClassMap n) (cA : h.ClassMap A) :
    h.ClassMap (fun i => bounded h (X i) (n i) (A i)) :=
  h.classMap_classSection _ (cn.pair h cA) (ModelOps.classMap_functions h (cn.comp h h.classMap_successor) cX)

def ProperPrefix (s t : M) := r (h.domain s) (h.domain t) ∧ Prefix h (h.domain s) s t

/-- Internal well-foundedness of the reverse proper-prefix relation. -/
def WF (A : M) := ∀ S, SubsetOf r S A → (∃ t, r t S) → ∃ t, r t S ∧ ∀ u, r u S → ¬ ProperPrefix h t u

theorem wf_mono {A B : M} (inc : SubsetOf r B A) (wf : WF h A) : WF h B :=
  fun S sub ne => wf S (fun x hx => inc x (sub x hx)) ne

end Word

/-- A set-coded homomorphism of the pointed power structures on X and Y. -/
structure PowerHom (N : NaturalNumbers h) (X Y C D f : M) : Prop where
  func : IsFunction r (h.powerSet (N.words X)) (h.powerSet (N.words Y)) f
  inter : ∀ A, SubsetOf r A (N.words X) → ∀ B, SubsetOf r B (N.words X) →
    h.value f (h.interSet A B) = h.interSet (h.value f A) (h.value f B)
  compl : ∀ A, SubsetOf r A (N.words X) → h.value f (h.diffSet (N.words X) A) = h.diffSet (N.words Y) (h.value f A)
  level : ∀ n, r n N.set → h.value f (h.functions n X) = h.functions n Y
  pull : ∀ n, r n N.set → ∀ m, r m N.set → ∀ π, IsFunction r m n π → ∀ A, SubsetOf r A (h.functions m X) →
    h.value f (Word.pull h X n π A) = Word.pull h Y n π (h.value f A)
  bounded : ∀ n, r n N.set → ∀ A, SubsetOf r A (h.functions (h.successor n) X) →
    h.value f (Word.bounded h X n A) = Word.bounded h Y n (h.value f A)
  wellFounded : ∀ A, SubsetOf r A (N.words X) → Word.WF h A → Word.WF h (h.value f A)
  point : h.value f (N.words C) = N.words D

end
end Cotorsion.GBC.Wilson
