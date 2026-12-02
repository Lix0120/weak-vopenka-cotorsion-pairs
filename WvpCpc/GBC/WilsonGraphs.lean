import WvpCpc.GBC.ClassConditions
import WvpCpc.GBC.WVPFormula

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

namespace Model

/-- The restriction of a class map to the internal ordinals, as a graph in the class part. -/
theorem ordinalGraph_mem {g : M → M} (hg : h.ClassMap g) :
    {p | ∃ a, OrdinalIn r a ∧ p = h.opair a (g a)} ∈ classes := by
  let φ : Elementary 1 1 := .ex (.ex ((Elementary.ordinal 1).conj ((Elementary.ordered 1 0 2).conj (.relation 0 1 0))))
  let K : Fin 1 → Set M := fun _ => h.classGraph g
  have H := h.comprehension φ K (fun _ => hg) Fin.elim0
  have eq : φ.classOf r K Fin.elim0 = {p | ∃ a, OrdinalIn r a ∧ p = h.opair a (g a)} := by
    ext p
    simp only [φ,Elementary.classOf,Set.mem_setOf_eq,Elementary.realize_ex,Elementary.realize_conj,
      Elementary.realize_ordinal,Elementary.realize_ordered,Elementary.realize_relation,h.ordered_iff,h.rel_classGraph,K]
    change (∃ a b, OrdinalIn r a ∧ p = h.opair a b ∧ b = g a) ↔ _
    exact ⟨fun ⟨a,_,oa,eq,eg⟩ => ⟨a,oa,eg ▸ eq⟩,fun ⟨a,oa,eq⟩ => ⟨a,g a,oa,eq,rfl⟩⟩
  exact eq ▸ H

/-- In a GBC model satisfying WVP, a class diagram of graphs indexed by the reverse ordinals
has an internal graph homomorphism other than its designated restriction. -/
theorem exists_nontrivial_of_modelWVP (hw : ModelWVP r classes)
    (g : M → M) (hg : h.ClassMap g) (graph : ∀ a, OrdinalIn r a → IsGraph r (g a))
    (restriction : M → M → M)
    (hom : ∀ a b, OrdinalIn r a → OrdinalIn r b → r a b ∨ a = b →
      IsGraphHom r (g b) (g a) (restriction a b)) :
    ∃ a b f, OrdinalIn r a ∧ OrdinalIn r b ∧ IsGraphHom r (g b) (g a) f ∧
      ∀ _ : r a b ∨ a = b, f ≠ restriction a b := by
  classical
  by_contra none
  let D : Set M := {p | ∃ a, OrdinalIn r a ∧ p = h.opair a (g a)}
  have rel (a y : M) : Rel r D a y ↔ OrdinalIn r a ∧ y = g a := by
    rw [h.rel_iff]
    exact ⟨fun ⟨i,oi,eq⟩ => by obtain ⟨e,f⟩ := h.opair_inj eq; exact ⟨e ▸ oi,e ▸ f⟩,
      fun ⟨oa,eq⟩ => ⟨a,oa,eq ▸ rfl⟩⟩
  apply hw
  refine ⟨D,h.ordinalGraph_mem hg,fun p ⟨a,oa,eq⟩ => ⟨a,g a,oa,graph _ oa,h.ordered_iff.2 eq⟩,
    fun a oa => ⟨g a,(rel _ _).2 ⟨oa,rfl⟩,fun y hy => ((rel _ _).1 hy).2⟩,?_⟩
  intro a b u v au bv
  obtain ⟨oa,rfl⟩ := (rel _ _).1 au
  obtain ⟨ob,rfl⟩ := (rel _ _).1 bv
  have canonical (f : M) (hf : IsGraphHom r (g b) (g a) f) : (r a b ∨ a = b) ∧ f = restriction a b := by
    by_contra fail
    exact none ⟨a,b,f,oa,ob,hf,fun e eq => fail ⟨e,eq⟩⟩
  exact ⟨⟨fun e => ⟨_,hom _ _ oa ob e⟩,fun ⟨f,hf⟩ => (canonical f hf).1⟩,
    fun f t hf ht => (canonical f hf).2.trans (canonical t ht).2.symm⟩

end Model
end Cotorsion.GBC
