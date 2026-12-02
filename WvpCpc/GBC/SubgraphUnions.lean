import WvpCpc.GBC.InducedSubgraphs
import WvpCpc.GBC.FiniteCardinality
import WvpCpc.GBC.FreeCoefficients

namespace Cotorsion.GBC.BoundedGraph
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

/-- An indexed union of small vertex sets is small if the product of the index set and κ embeds in κ. -/
theorem union_smallSubsets {D H I z p : M} (fz : IsFunction r D (smallSubsets h H I) z)
    (ip : Injection h (h.product D I) I p) : r (h.unionSet (h.range z)) (smallSubsets h H I) := by
  let U := h.unionSet (h.range z)
  let Z := h.value z
  have cZ : h.ClassMap Z := (h.classMap_const z).apply h h.classMap_id
  have memU (x : M) : r x U ↔ ∃ n, r n D ∧ r x (Z n) := by
    rw [h.mem_unionSet]
    constructor
    · rintro ⟨V,hV,hx⟩
      obtain ⟨n,hn,rfl⟩ := (InternalModule.FreeModule.word_range fz).1 hV
      exact ⟨n,hn,hx⟩
    · rintro ⟨n,hn,hx⟩
      exact ⟨_,(InternalModule.FreeModule.word_range fz).2 ⟨n,hn,rfl⟩,hx⟩
  have small (n : M) (hn : r n D) := (mem_smallSubsets h).1 (h.value_mem fz hn)
  let R := {q | r (h.second q) D ∧ r (h.first q) (Z (h.second q))}
  have cR : R ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    (h.classMap_first.membership h (h.classMap_second.comp h cZ))
  obtain ⟨idx,ci,select⟩ := h.choiceMap cR
  have irel (x n : M) : Rel r R x n ↔ r n D ∧ r x (Z n) := by simp [R,h.rel_iff]
  have idx_ok (x : M) (hx : r x U) : r (idx x) D ∧ r x (Z (idx x)) := by
    obtain ⟨n,hn⟩ := (memU x).1 hx
    exact (irel x _).1 (select x ⟨n,(irel x n).2 hn⟩)
  let C := {q | Injection h (Z (h.first q)) I (h.second q)}
  have cC : C ∈ classes := ModelOps.injection_class h (h.classMap_first.comp h cZ) (h.classMap_const I) h.classMap_second
  obtain ⟨f,cf,choose⟩ := h.choiceMap cC
  have frel (n t : M) : Rel r C n t ↔ Injection h (Z n) I t := by simp [C,h.rel_iff]
  have inj (n : M) (hn : r n D) : Injection h (Z n) I (f n) := by
    obtain ⟨t,ht⟩ := (small n hn).2
    exact (frel n _).1 (choose n ⟨t,(frel n t).2 ht⟩)
  let key (x : M) := h.opair (idx x) (h.value (f (idx x)) x)
  have ck : h.ClassMap key := ci.pair h ((ci.comp h cf).apply h h.classMap_id)
  have km (x : M) (hx : r x U) : r (key x) (h.product D I) :=
    h.pair_mem_product.2 ⟨(idx_ok x hx).1,h.value_mem (inj _ (idx_ok x hx).1).func (idx_ok x hx).2⟩
  obtain ⟨_,g,fg,ev,_⟩ := ck.onSet h U
  have ig : Injection h U (h.product D I) g := by
    refine ⟨h.IsFunction_of_values fg (fun x hx => (ev x hx).symm ▸ km x hx),?_⟩
    intro x hx y hy e
    rw [ev x hx,ev y hy] at e
    obtain ⟨n,eq⟩ := h.opair_inj e
    have m := idx_ok x hx
    exact (inj _ m.1).inj x m.2 y (n.symm ▸ (idx_ok y hy).2)
      (eq.trans (congrArg (fun i => h.value (f i) y) n.symm))
  refine (mem_smallSubsets h).2 ⟨?_,_,ig.then_inj ip⟩
  intro x hx
  obtain ⟨n,hn,m⟩ := (memU x).1 hx
  exact (small n hn).1 x m

theorem smallSubsets_countably_directed (N : NaturalNumbers h) {H I p : M}
    (ip : Injection h (h.product N.set I) I p) (z : M) (fz : IsFunction r N.set (smallSubsets h H I) z) :
    ∃ A, r A (smallSubsets h H I) ∧ ∀ n, r n N.set → SubsetOf r (h.value z n) A := by
  refine ⟨_,union_smallSubsets fz ip,fun n hn x hx => (h.mem_unionSet _ _).2 ?_⟩
  exact ⟨_,(InternalModule.FreeModule.word_range fz).2 ⟨n,hn,rfl⟩,hx⟩

end Cotorsion.GBC.BoundedGraph
