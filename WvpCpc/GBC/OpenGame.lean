import WvpCpc.GBC.CofinalSections
import WvpCpc.GBC.WilsonCardinal

namespace Cotorsion.GBC
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- At position x, player I chooses a move j, and player II chooses the next position from the replies. -/
structure OpenGame (h : Model r classes) where
  positions : M
  moves : M → M
  replies : M → M → M
  moves_class : h.ClassMap moves
  replies_class : ∀ {x j : M → M}, h.ClassMap x → h.ClassMap j → h.ClassMap (fun p => replies (x p) (j p))
  inside : ∀ x, r x positions → ∀ j, r j (moves x) → SubsetOf r (replies x j) positions

namespace OpenGame
variable (G : OpenGame h)

private theorem allReplies_class {x j U : M → M} (cx : h.ClassMap x) (cj : h.ClassMap j) (cU : h.ClassMap U) :
    {p | SubsetOf r (G.replies (x p) (j p)) (U p)} ∈ classes :=
  h.subset_class (G.replies_class cx cj) cU

private theorem earlier_class : h.ClassMap (fun s => h.unionSet (h.range s)) := h.classMap_range.comp h h.classMap_unionSet

private theorem challenge_class : {p | ∃ j, r j (G.moves (h.second p)) ∧
    SubsetOf r (G.replies (h.second p) j) (h.unionSet (h.range (h.first p)))} ∈ classes := by
  apply h.exists_class
  let x := h.classMap_first.comp h h.classMap_second
  let s := h.classMap_first.comp h h.classMap_first
  exact h.class_conj (h.classMap_second.membership h (x.comp h G.moves_class)) (G.allReplies_class x h.classMap_second (s.comp h earlier_class))

private def losingStep (s : M) := h.classSection G.challenge_class s G.positions

private theorem losingStep_class : h.ClassMap G.losingStep := h.classMap_classSection _ h.classMap_id (h.classMap_const _)

private theorem mem_losingStep {s x : M} : r x (G.losingStep s) ↔
    r x G.positions ∧ ∃ j, r j (G.moves x) ∧ SubsetOf r (G.replies x j) (h.unionSet (h.range s)) := by
  simp only [losingStep,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

private def lost : M → M := (ModelOps.ordinal_recursion h G.losingStep_class).choose
private theorem lost_class : h.ClassMap G.lost := (ModelOps.ordinal_recursion h G.losingStep_class).choose_spec.1

private theorem lost_iff {a x : M} (oa : OrdinalIn r a) : r x (G.lost a) ↔
    r x G.positions ∧ ∃ j, r j (G.moves x) ∧ ∀ y, r y (G.replies x j) → ∃ b, r b a ∧ r y (G.lost b) := by
  obtain ⟨s,_,fs,ev,eq⟩ := (ModelOps.ordinal_recursion h G.losingStep_class).choose_spec.2 a oa
  change G.lost a = G.losingStep s at eq
  change ∀ i, r i a → h.value s i = G.lost i at ev
  have earlier (y : M) : r y (h.unionSet (h.range s)) ↔ ∃ b, r b a ∧ r y (G.lost b) := by
    rw [h.mem_unionSet]
    constructor
    · rintro ⟨v,mv,my⟩
      obtain ⟨b,mb,rfl⟩ := (InternalModule.FreeModule.word_range fs).1 mv
      exact ⟨b,mb,ev b mb ▸ my⟩
    · rintro ⟨b,mb,my⟩
      exact ⟨_,(InternalModule.FreeModule.word_range fs).2 ⟨b,mb,rfl⟩,(ev b mb).symm ▸ my⟩
  simp only [eq,G.mem_losingStep,SubsetOf,earlier]

private def Loses (x : M) := ∃ a, OrdinalIn r a ∧ r x (G.lost a)
private theorem loses_class {x : M → M} (cx : h.ClassMap x) : {p | G.Loses (x p)} ∈ classes :=
  h.exists_class (h.class_conj (h.classMap_second.preimage h h.ordinalClass_mem)
    ((h.classMap_first.comp h cx).membership h (h.classMap_second.comp h G.lost_class)))

/-- The set of positions from which II can play forever. -/
def winning := (h.separation _ (h.class_neg (G.loses_class h.classMap_id)) G.positions).choose
private theorem mem_winning {x : M} : r x G.winning ↔ r x G.positions ∧ ¬G.Loses x :=
  (h.separation _ (h.class_neg (G.loses_class h.classMap_id)) G.positions).choose_spec x

private theorem rank_exists : ∃ rank : M → M, h.ClassMap rank ∧ ∀ x, G.Loses x →
    OrdinalIn r (rank x) ∧ r x (G.lost (rank x)) ∧ ∀ b, r b (rank x) → ¬r x (G.lost b) := by
  let C := {p | OrdinalIn r (h.second p) ∧ r (h.first p) (G.lost (h.second p)) ∧
    ∀ b, r b (h.second p) → ¬r (h.first p) (G.lost b)}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.preimage h h.ordinalClass_mem) (h.class_conj
    (h.classMap_first.membership h (h.classMap_second.comp h G.lost_class))
    (h.all_mem_class h.classMap_second (h.class_neg ((h.classMap_first.comp h h.classMap_first).membership h (h.classMap_second.comp h G.lost_class)))))
  obtain ⟨rank,cr,choose⟩ := h.choiceMap cc
  have rel (x a : M) : Rel r C x a ↔ OrdinalIn r a ∧ r x (G.lost a) ∧ ∀ b, r b a → ¬r x (G.lost b) := by simp [C,h.rel_iff]
  refine ⟨rank,cr,fun x loss => (rel x _).1 (choose x ?_)⟩
  obtain ⟨a,oa,ma,min⟩ := h.first_ordinal ((h.classMap_const x).membership h G.lost_class) loss
  exact ⟨a,(rel _ _).2 ⟨oa,ma,min⟩⟩

def rank := G.rank_exists.choose
theorem rank_class : h.ClassMap G.rank := G.rank_exists.choose_spec.1

/-- Every legal challenge from a winning position admits a winning reply. -/
theorem winning_iff {x : M} : r x G.winning ↔ r x G.positions ∧
    ∀ j, r j (G.moves x) → ∃ y, r y (G.replies x j) ∧ r y G.winning := by
  classical
  constructor
  · rintro mx
    obtain ⟨pos,safe⟩ := G.mem_winning.1 mx
    refine ⟨pos,fun j mj => ?_⟩
    by_contra! no
    let a := h.ordinalBound (h.classImage G.rank_class (G.replies x j))
    have oa : OrdinalIn r a := h.ordinalBound_ordinal _
    apply safe
    refine ⟨a,oa,(G.lost_iff oa).2 ⟨pos,j,mj,fun y my => ?_⟩⟩
    have fail : G.Loses y := by
      by_contra hy
      exact no y my (G.mem_winning.2 ⟨G.inside x pos j mj y my,hy⟩)
    obtain ⟨oy,fy,_⟩ := G.rank_exists.choose_spec.2 y fail
    exact ⟨G.rank y,h.lt_ordinalBound oy ((h.mem_classImage G.rank_class _ _).2 ⟨y,my,rfl⟩),fy⟩
  · rintro ⟨pos,next⟩
    apply G.mem_winning.2
    refine ⟨pos,?_⟩
    rintro ⟨a,oa,loss⟩
    obtain ⟨_,j,mj,below⟩ := (G.lost_iff oa).1 loss
    obtain ⟨y,my,win⟩ := next j mj
    obtain ⟨b,ba,ly⟩ := below y my
    exact (G.mem_winning.1 win).2 ⟨b,Model.ordinal_mem oa ba,ly⟩

/-- On the complement of the winning set, I can force a strict drop in the ordinal rank. -/
theorem losing_move {x : M} (pos : r x G.positions) (nowin : ¬r x G.winning) :
    OrdinalIn r (G.rank x) ∧ ∃ j, r j (G.moves x) ∧ ∀ y, r y (G.replies x j) → ¬r y G.winning ∧ r (G.rank y) (G.rank x) := by
  have lose : G.Loses x := by
    by_contra no
    exact nowin (G.mem_winning.2 ⟨pos,no⟩)
  obtain ⟨o,l,_⟩ := G.rank_exists.choose_spec.2 x lose
  obtain ⟨_,j,mj,lower⟩ := (G.lost_iff o).1 l
  refine ⟨o,j,mj,fun y my => ?_⟩
  obtain ⟨b,br,lost⟩ := lower y my
  have ob := Model.ordinal_mem o br
  have ly : G.Loses y := ⟨b,ob,lost⟩
  obtain ⟨oy,_,minimal⟩ := G.rank_exists.choose_spec.2 y ly
  refine ⟨fun w => (G.mem_winning.1 w).2 ly,?_⟩
  rcases h.ordinal_trichotomy oy ob with lt | eq | gt
  · exact o.1 b br _ lt
  · change G.rank y = b at eq
    rwa [eq]
  · exact (minimal b gt lost).elim

end OpenGame
end
end Cotorsion.GBC
