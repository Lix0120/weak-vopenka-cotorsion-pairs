import WvpCpc.GBC.CoherentProjections

namespace Cotorsion.GBC.OpenGame
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (G : OpenGame h)

theorem losing_strategy : ∃ f : M → M, h.ClassMap f ∧ ∀ x, r x G.positions → ¬r x G.winning →
    r (f x) (G.moves x) ∧ ∀ y, r y (G.replies x (f x)) → ¬r y G.winning ∧ r (G.rank y) (G.rank x) := by
  let P := {p | r (h.second p) (G.moves (h.first p)) ∧
    ∀ y, r y (G.replies (h.first p) (h.second p)) → ¬r y G.winning ∧ r (G.rank y) (G.rank (h.first p))}
  have cP : P ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_first.comp h G.moves_class))
    (h.all_mem_class (G.replies_class h.classMap_first h.classMap_second)
      (h.class_conj (h.class_neg (h.classMap_second.membership h (h.classMap_const _)))
        ((h.classMap_second.comp h G.rank_class).membership h ((h.classMap_first.comp h h.classMap_first).comp h G.rank_class))))
  obtain ⟨f,cf,choose⟩ := h.choiceMap cP
  have rel (x j : M) : Rel r P x j ↔ r j (G.moves x) ∧ ∀ y, r y (G.replies x j) → ¬r y G.winning ∧ r (G.rank y) (G.rank x) := by simp [h.rel_iff,P]
  refine ⟨f,cf,fun x pos no => (rel _ _).1 (choose x ?_)⟩
  obtain ⟨_,j,m,reply⟩ := G.losing_move pos no
  exact ⟨j,(rel _ _).2 ⟨m,reply⟩⟩

end Cotorsion.GBC.OpenGame

namespace Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D B : M} (T : InverseSystems h D B) (b : M)
noncomputable section

/-- A section on a hull closed under the losing strategy gives winning positions. -/
theorem wins_of_section {J s : M} (sub : SubsetOf r J D) (hs : (T.onSubset sub).Section b s)
    {f : M → M} (closed : ∀ i, r i J → ¬T.Wins b i (h.value s i) → r (f (h.opair i (h.value s i))) J)
    (attack : ∀ x, r x (T.game b).positions → ¬r x (T.game b).winning →
      r (f x) ((T.game b).moves x) ∧ ∀ y, r y ((T.game b).replies x (f x)) →
        ¬r y (T.game b).winning ∧ r ((T.game b).rank y) ((T.game b).rank x)) :
    ∀ i, r i J → T.Wins b i (h.value s i) := by
  let pos (i : M) := h.opair i (h.value s i)
  let cp := h.classMap_id.pair h ((h.classMap_const s).apply h h.classMap_id)
  let cr := cp.comp h (T.game b).rank_class
  let loseC := h.class_neg (cp.membership h (h.classMap_const (T.game b).winning))
  let bad := (h.separation _ loseC J).choose
  have mb (i : M) : r i bad ↔ r i J ∧ ¬T.Wins b i (h.value s i) :=
    (h.separation _ loseC J).choose_spec i
  let R := h.classImage cr bad
  intro i mi
  by_contra no
  have ne : ∃ a, r a R := ⟨_,(h.mem_classImage cr _ _).2 ⟨i,(mb _).2 ⟨mi,no⟩,rfl⟩⟩
  obtain ⟨a,ma,min⟩ := h.class_foundation (h.classMap_id.membership h (h.classMap_const R)) ne
  obtain ⟨j,mj,rfl⟩ := (h.mem_classImage cr _ _).1 ma
  obtain ⟨jJ,lose⟩ := (mb _).1 mj
  have jp := (T.pair_mem_positions b).2 ⟨sub _ jJ,hs.mem _ jJ⟩
  obtain ⟨legal,reply⟩ := attack (pos j) jp lose
  let l := f (pos j)
  have lJ : r l J := closed j jJ lose
  change r l (cone (h:=h) D (h.first (h.opair j (h.value s j)))) at legal
  rw [h.first_pair] at legal
  have lift := hs.restrict j jJ l lJ (mem_cone.1 legal).2
  have ok : r (pos l) ((T.game b).replies (pos j) l) := (T.mem_replies b).2 ⟨h.value s l,rfl,sub _ lJ,hs.mem _ lJ,lift⟩
  obtain ⟨fail,lt⟩ := reply _ ok
  exact min _ lt ((h.mem_classImage cr _ _).2 ⟨l,(mb _).2 ⟨lJ,fail⟩,rfl⟩)

end
end Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
