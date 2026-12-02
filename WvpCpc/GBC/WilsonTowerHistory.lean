import WvpCpc.GBC.WilsonStageAgreement
import WvpCpc.GBC.WilsonSection

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem pair_parts_mem {Z a b : M} (tr : TransitiveSet r Z) (hp : r (h.opair a b) Z) : r a Z ∧ r b Z := by
  have ab := tr _ hp _ (show r (h.upair a b) (h.opair a b) from h.mem_upair.2 (Or.inr rfl))
  exact ⟨tr _ ab _ (h.mem_upair.2 (Or.inl rfl)),tr _ ab _ (h.mem_upair.2 (Or.inr rfl))⟩

namespace LocalEmbedding
variable {U W j : M} (J : LocalEmbedding h U W j)
include J

theorem map_subset {A B : M} (au : r A U) (bu : r B U) (ab : SubsetOf r A B) :
    SubsetOf r (h.value j A) (h.value j B) :=
  (J.bounded (.allIn 2 0 (.mem 2 1)) (fun i => if i = 0 then (0 : Fin 2) else 1) ![A,B]
    (fun i => by fin_cases i <;> assumption)).1 ab

theorem map_transitive {Z : M} (zu : r Z U) (tz : TransitiveSet r Z) : TransitiveSet r (h.value j Z) :=
  (J.bounded (.allIn 1 0 (.allIn 2 1 (.mem 2 0))) (fun _ => (0 : Fin 1)) ![Z] (fun i => by fin_cases i; exact zu)).1 tz

theorem map_pair {a b : M} (pu : r (h.opair a b) U) : h.value j (h.opair a b) = h.opair (h.value j a) (h.value j b) := by
  have parts := pair_parts_mem J.source pu
  let v : Fin 3 → Members U r := ![⟨a,parts.1⟩,⟨b,parts.2⟩,⟨h.opair a b,pu⟩]
  have e := (J.elementary (Elementary.ordered 0 1 2) v).1 ((Elementary.realize_ordered _ _ _ 0 1 2).2
    ((ordered_absolute J.source).2 (h.is_opair a b)))
  exact h.ordered_iff.1 ((ordered_absolute J.target).1 ((Elementary.realize_ordered _ _ _ 0 1 2).1 e))

end LocalEmbedding

namespace TowerHistory
variable (h) (s : M) {g : M → M} (hg : h.ClassMap g)

private def nodeAt (p : M) := h.opair s (g (h.second p))
include hg in
private theorem node_class : h.ClassMap (nodeAt h s (g := g)) :=
  (h.classMap_const s).pair h (h.classMap_second.comp h hg)

/-- The scalar set and the stage records through a, as one function on a+1. -/
def history (a : M) := h.table _ (node_class h s hg) h.emptySet (h.successor a)

theorem history_class : h.ClassMap (history h s hg) :=
  Model.ClassMap.table_params h (node_class h s hg) (h.classMap_const _) h.classMap_successor

theorem mem_history {a z : M} : r z (history h s hg a) ↔
    ∃ i, r i (h.successor a) ∧ z = h.opair i (h.opair s (g i)) := by
  simp only [history,h.mem_table,nodeAt,h.second_pair]

theorem history_mono {a b : M} (ob : OrdinalIn r b) (ab : r a b) : SubsetOf r (history h s hg a) (history h s hg b) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (mem_history h s hg).1 hz
  exact (mem_history h s hg).2 ⟨i,(h.mem_successor _ _).2 (Or.inr (((h.mem_successor _ _).1 hi).elim (fun e => e ▸ ab) (ob.1 a ab i))),rfl⟩

/-- At every rank cut the histories are ordered by extension. -/
theorem cut_mono (R : RankData h) (γ : M) {i k A B : M} (ok : OrdinalIn r k) (ik : r i k)
    (ia : GraphEntry r (R.cut (history_class h s hg) γ) i A)
    (kb : GraphEntry r (R.cut (history_class h s hg) γ) k B) : SubsetOf r A B := by
  have resolve {z v : M} (e : GraphEntry r (R.cut (history_class h s hg) γ) z v) : v = history h s hg z := by
    exact h.rel_classGraph.1 ((h.rel_iff _).2 (((R.mem_cut _).1 (h.graphEntry_iff.1 e)).2))
  rw [resolve ia,resolve kb]
  exact history_mono h s hg ok ik

theorem image_cut_mono (R : RankData h) {U W j : M} (J : LocalEmbedding h U W j) {γ : M}
    (og : OrdinalIn r γ) (gu : r (R.level γ) U) (cu : r (R.cut (history_class h s hg) γ) U) {i k A B : M}
    (ok : OrdinalIn r k) (ik : r i k) (ia : GraphEntry r (h.value j (R.cut (history_class h s hg) γ)) i A)
    (kb : GraphEntry r (h.value j (R.cut (history_class h s hg) γ)) k B) : SubsetOf r A B := by
  let φ : BoundedFormula := .allIn 2 0 (.allIn 3 0 (.allIn 4 0 (.allIn 5 0
    (.imp (.ordinal 3) (.imp (.mem 2 3) (.imp (.entry 1 2 4) (.imp (.entry 1 3 5) (.allIn 6 4 (.mem 6 5)))))))))
  let ρ (i : ℕ) : Fin 2 := if i = 0 then 0 else 1
  let p : Fin 2 → M := ![R.level γ,R.cut (history_class h s hg) γ]
  have law : φ.holds r (p ∘ ρ) := fun _ _ _ _ _ _ _ _ => cut_mono h s hg R γ
  have transfer := (J.bounded φ ρ p (fun i => by fin_cases i <;> assumption)).1 law
  have tr := J.map_transitive gu (R.level_transitive og)
  have sub := J.map_subset cu gu (R.cut_sub (history_class h s hg) γ)
  have ha := pair_parts_mem tr (sub _ (h.graphEntry_iff.1 ia))
  have hb := pair_parts_mem tr (sub _ (h.graphEntry_iff.1 kb))
  exact transfer i ha.1 k hb.1 A ha.2 B hb.2 ok ik ia kb

/-- The image of the history through κ extends the history through κ+1. -/
theorem history_subset_image (R : RankData h) {V W j : M} (J : LocalEmbedding h V W j) {γ κ : M}
    (og : OrdinalIn r γ) (ok : OrdinalIn r κ) (vg : r (R.level γ) V) (cu : r (R.cut (history_class h s hg) γ) V)
    (first : r (h.opair κ (history h s hg κ)) (R.level γ))
    (next : r (h.opair (h.successor κ) (history h s hg (h.successor κ))) (R.level γ))
    (jump : r (h.successor κ) (h.value j κ))
    (agrees : ∀ x, r x (R.level γ) → (r x (h.value j (R.cut (history_class h s hg) γ)) ↔ x ∈ h.classGraph (history h s hg))) :
    SubsetOf r (history h s hg (h.successor κ)) (h.value j (history h s hg κ)) := by
  have both := pair_parts_mem J.source (J.source _ vg _ first)
  apply image_cut_mono h s hg R J og vg cu (J.ordinal both.1 ok) jump
  · exact h.graphEntry_iff.2 ((agrees _ next).2 ⟨_,rfl⟩)
  · apply (J.entry cu both.1 both.2).1
    exact h.graphEntry_iff.2 ((R.mem_cut _).2 ⟨first,⟨_,rfl⟩⟩)

end TowerHistory
end
end Cotorsion.GBC.Wilson
