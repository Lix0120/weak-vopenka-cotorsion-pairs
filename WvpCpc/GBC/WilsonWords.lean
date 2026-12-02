import WvpCpc.GBC.WilsonFinite
import WvpCpc.GBC.FirstStage

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

/-- The internal natural numbers, including every natural number of the model. -/
structure NaturalNumbers where
  set : M
  ordinal : OrdinalIn r set
  zero_mem : r h.emptySet set
  succ_mem : ∀ n, r n set → r (h.successor n) set
  least : ∀ s, InductiveSet r s → SubsetOf r set s

theorem naturalNumbers_exist : Nonempty (NaturalNumbers h) := by
  obtain ⟨w,ow,iw⟩ := h.infinite_ordinal
  let φ : Elementary 0 1 := .all ((Elementary.inductiveSet 0).imp (.mem 1 0))
  obtain ⟨ω,m⟩ := h.separate φ Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0 w
  have mem (n : M) : r n ω ↔ r n w ∧ ∀ u, InductiveSet r u → r n u := by simpa [φ,Elementary.realize] using m n
  have I : InductiveSet r ω := h.inductive_iff.2 ⟨(mem _).2 ⟨(h.inductive_iff.1 iw).1,fun _ i => (h.inductive_iff.1 i).1⟩,
    fun n hn => (mem _).2 ⟨(h.inductive_iff.1 iw).2 _ ((mem _).1 hn).1,fun u i => (h.inductive_iff.1 i).2 _ (((mem _).1 hn).2 u i)⟩⟩
  have least (s : M) (i : InductiveSet r s) : SubsetOf r ω s := fun n hn => ((mem _).1 hn).2 s i
  obtain ⟨D,mD⟩ := h.separate (Elementary.subsetOf (k:=0) (n:=2) 0 1) Fin.elim0 (fun i => Fin.elim0 i) ![ω] ω
  have d (k : M) : r k D ↔ r k ω ∧ SubsetOf r k ω := by simpa using mD k
  have ind : InductiveSet r D := h.inductive_iff.2 ⟨(d _).2 ⟨(h.inductive_iff.1 I).1,fun _ e => (h.not_mem_empty _ e).elim⟩,
    fun k hk => (d _).2 ⟨(h.inductive_iff.1 I).2 k ((d _).1 hk).1,fun t ht => ((h.mem_successor _ _).1 ht).elim (fun e => e ▸ ((d _).1 hk).1) (((d _).1 hk).2 t)⟩⟩
  exact ⟨⟨ω,⟨fun n hn => ((d _).1 (least D ind n hn)).2,fun n hn => (Model.ordinal_mem ow ((mem _).1 hn).1).1⟩,(h.inductive_iff.1 I).1,(h.inductive_iff.1 I).2,least⟩⟩

namespace NaturalNumbers
variable {h} (N : NaturalNumbers h)

theorem zero : r h.emptySet N.set := N.zero_mem
theorem succ {n : M} (hn : r n N.set) : r (h.successor n) N.set := N.succ_mem n hn

theorem induction_class {P : Set M} (p : P ∈ classes) (z : h.emptySet ∈ P)
    (s : ∀ n, r n N.set → n ∈ P → h.successor n ∈ P) : ∀ n, r n N.set → n ∈ P := by
  obtain ⟨S,mS⟩ := h.separation P p N.set
  have ind : InductiveSet r S := h.inductive_iff.2 ⟨(mS _).2 ⟨N.zero,z⟩,fun n hn => (mS _).2 ⟨N.succ ((mS _).1 hn).1,s n ((mS _).1 hn).1 ((mS _).1 hn).2⟩⟩
  exact fun n hn => ((mS n).1 (N.least S ind n hn)).2

end NaturalNumbers
namespace ModelOps

theorem classMap_functions {A B : M → M} (hcA : h.ClassMap A) (hcB : h.ClassMap B) : h.ClassMap (fun x => h.functions (A x) (B x)) := by
  let w := Expr.var (A := ℕ)
  let φ : SetFormula 2 := .ex 2 (.ex 3 (AlgebraFormula.conjunction [
    .pred 0 (.pair (w 1) (w 2)),.pred 1 (.pair (w 1) (w 3)),
    .all 4 (.iff (.mem (w 4) (w 0)) (AlgebraFormula.function.call [w 2,w 3,w 4]))]))
  let K := ![h.classGraph A,h.classGraph B]
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula φ K (fun i => by fin_cases i <;> first | exact hcA | exact hcB) σ Fin.elim0
  intro x y
  have graph (g : M → M) (s t : M) : h.opair s t ∈ h.classGraph g ↔ t = g s := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [φ,K,σ,w,AlgebraFormula.conjunction,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,Function.update,graph,GraphFormula.interpret_function]
  exact ⟨fun e => h.extensional _ _ (fun t => (e t).trans h.mem_functions.symm),fun e => e ▸ fun _ => h.mem_functions⟩

end ModelOps
namespace NaturalNumbers
variable {h} (N : NaturalNumbers h)

private def levelAt (z : M) := h.functions (h.second z) (h.first z)
private theorem classMap_levelAt : h.ClassMap (levelAt (h:=h)) := ModelOps.classMap_functions h h.classMap_second h.classMap_first

def words (X : M) := h.unionSet (h.range (h.table levelAt classMap_levelAt X N.set))
theorem words_class : h.ClassMap N.words :=
  ((Model.ClassMap.table_params h classMap_levelAt h.classMap_id (h.classMap_const N.set)).comp h h.classMap_range).comp h h.classMap_unionSet

theorem mem_words {X s : M} : r s (N.words X) ↔ ∃ n, r n N.set ∧ IsFunction r n X s := by
  rw [words,h.mem_unionSet]
  simp only [h.mem_range,h.graphEntry_iff,h.mem_table]
  constructor
  · rintro ⟨A,⟨_,n,hn,eq⟩,sa⟩
    have eq' : A = h.functions n X := by simpa [levelAt] using (h.opair_inj eq).2
    exact ⟨n,hn,h.mem_functions.1 (eq' ▸ sa)⟩
  · rintro ⟨n,hn,hs⟩
    exact ⟨_,⟨n,n,hn,by simp [levelAt]⟩,h.mem_functions.2 hs⟩

theorem word_domain {X s : M} (hs : r s (N.words X)) : r (h.domain s) N.set ∧ IsFunction r (h.domain s) X s := by
  obtain ⟨n,hn,hf⟩ := N.mem_words.1 hs
  rw [h.domain_of_function hf]
  exact ⟨hn,hf⟩

end NaturalNumbers
end
end Cotorsion.GBC.Wilson
