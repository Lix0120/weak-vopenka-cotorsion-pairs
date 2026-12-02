import WvpCpc.GBC.PIDIdeal
import WvpCpc.GBC.FirstUncountable

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

/-- An uncountable set in the model contains a copy of ω₁ in the model. -/
theorem omegaOne_injection_of_uncountable {Y : M} (big : ¬CardLE h Y N.set) : CardLE h N.omegaOne Y := by
  let C := {p | r (h.second p) Y ∧ ¬r (h.second p) (h.range (h.first p))}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const Y))
    (h.class_neg (h.classMap_second.membership h (h.classMap_first.comp h h.classMap_range)))
  obtain ⟨pick,cp,spec⟩ := h.choiceMap cc
  have rel (s z : M) : Rel r C s z ↔ r z Y ∧ ¬r z (h.range s) := by simp [C,h.rel_iff]
  obtain ⟨F,cF,rec⟩ := ModelOps.ordinal_recursion h cp
  have fresh (i : M) (mi : r i N.omegaOne) : r (F i) Y ∧ ∀ j, r j i → F i ≠ F j := by
    obtain ⟨s,B,fs,ev,e⟩ := rec i (Model.ordinal_mem N.omegaOne_ordinal mi)
    have small : CardLE h (h.range s) N.set := by
      have cf := (h.classMap_const s).apply h h.classMap_id
      have eq : h.range s = h.classImage cf i := h.extensional _ _ (fun x => (word_range fs).trans (h.mem_classImage cf i x).symm)
      rw [eq]
      exact (CardLE.image_le cf).trans (N.countable_of_mem_omegaOne mi)
    have missing : ∃ z, r z Y ∧ ¬r z (h.range s) := by
      by_contra! all
      exact big ((CardLE.of_subset all).trans small)
    obtain ⟨z,mz⟩ := missing
    obtain ⟨yes,absent⟩ := (rel s _).1 (spec s ⟨z,(rel s _).2 mz⟩)
    exact ⟨e ▸ yes,fun j mj eq => absent ((word_range fs).2 ⟨j,mj,(ev _ mj).trans (eq.symm.trans e)⟩)⟩
  apply CardLE.of_classMap cF (fun i mi => (fresh i mi).1)
  intro i mi j mj e
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.omegaOne_ordinal mi) (Model.ordinal_mem N.omegaOne_ordinal mj) with lt|eq|gt
  · exact ((fresh _ mj).2 _ lt e.symm).elim
  · exact eq
  · exact ((fresh _ mi).2 _ gt e).elim

theorem not_finite_omega : ¬N.IsFinite N.set := by
  rintro ⟨_,hn,_,_,onto⟩
  obtain ⟨f,inj,_⟩ := onto.section_injection
  exact N.not_injection_of_lt hn N.ordinal hn f inj

theorem finite_of_countable_subsets {X : M}
    (small : ∀ a, SubsetOf r a X → CardLE h a N.set → N.IsFinite a) : N.IsFinite X := by
  by_contra no
  obtain ⟨f,j⟩ := N.injection_of_not_finite no
  let cf := (h.classMap_const f).apply h h.classMap_id
  let a := h.classImage cf N.set
  have sm := small a (fun x mx => by obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cf _ _).1 mx; exact h.value_mem j.func mi) (CardLE.image_le cf)
  exact N.not_finite_omega (sm.of_cardLE N (CardLE.of_classMap cf (fun i mi => (h.mem_classImage cf _ _).2 ⟨i,mi,rfl⟩) j.inj))

end
end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

/-- The first alternative of PID is impossible for the trace ideal of a coloring. -/
theorem countable_of_trace_homogeneous {D c Y : M} (fc : IsFunction r (h.product D D) N.set c)
    (upper : ∀ a, SubsetOf r a D → CardLE h a N.omegaOne → ∃ E, r E D ∧ ∀ x, r x a → SubsetOf r x E)
    (sy : SubsetOf r Y D) (all : ∀ a, SubsetOf r a Y → CardLE h a N.set → r a (traceIdeal N D c)) :
    CardLE h Y N.set := by
  by_contra big
  obtain ⟨f,j⟩ := N.omegaOne_injection_of_uncountable big
  let cf := (h.classMap_const f).apply h h.classMap_id
  let Z := h.classImage cf N.omegaOne
  have zy : SubsetOf r Z Y := fun _ mz => by
    obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cf _ _).1 mz
    exact h.value_mem j.func mi
  obtain ⟨E,me,ub⟩ := upper Z (fun x m => sy x (zy x m)) (CardLE.image_le cf)
  let F (n : M) := h.interSet Z (colorRow h D c n E)
  have cF : h.ClassMap F := h.classMap_interSet (h.classMap_const Z) (colorRow_class h.classMap_id (h.classMap_const E))
  have finite (n : M) (mn : r n N.set) : N.IsFinite (F n) := by
    apply N.finite_of_countable_subsets
    intro a sub cnt
    have good := all a (fun x mx => zy x (h.mem_interSet.1 (sub x mx)).1) cnt
    apply (((mem_traceIdeal N).1 good).2.2 E me n mn).subset N
    exact fun x mx => h.mem_interSet.2 ⟨mx,(h.mem_interSet.1 (sub x mx)).2⟩
  have cnt := CardLE.indexed_union N cF N.ordinal (fun _ m => m) (CardLE.of_subset (fun _ m => m))
    (fun n mn => (finite n mn).countable N)
  have cov : SubsetOf r Z (h.unionSet (h.classImage cF N.set)) := by
    intro x mx
    let n := color (h:=h) c x E
    have xd := sy x (zy x mx)
    have mn : r n N.set := h.value_mem fc (h.pair_mem_product.2 ⟨xd,me⟩)
    exact (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cF _ _).2 ⟨n,mn,rfl⟩,
      h.mem_interSet.2 ⟨mx,mem_colorRow.2 ⟨xd,ub x mx,fun _ m => m⟩⟩⟩
  exact N.omegaOne_uncountable ((CardLE.of_classMap cf (fun i mi => (h.mem_classImage cf _ _).2 ⟨i,mi,rfl⟩) j.inj).trans
    ((CardLE.of_subset cov).trans cnt))

end
end Cotorsion.GBC.Wilson.DirectedSet
