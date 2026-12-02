import WvpCpc.GBC.WilsonFixedStages

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem LocalEmbedding.successor_mem_of_limit {V W j κ : M} (J : LocalEmbedding h V W j)
    (ku : r κ V) (ok : OrdinalIn r κ) (lim : h.successor (h.unionSet κ) ≠ κ) (jump : r κ (h.value j κ)) :
    r (h.successor κ) (h.value j κ) := by
  have above (x : M) (hx : r x κ) : ∃ y, r y κ ∧ r x y := by
    by_contra! last
    have e : κ = h.successor x := by
      apply h.extensional
      intro y
      rw [h.mem_successor]
      refine ⟨fun hy => ?_,fun m => m.elim (fun e => e ▸ hx) (ok.1 x hx y)⟩
      rcases h.ordinal_trichotomy (Model.ordinal_mem ok hy) (Model.ordinal_mem ok hx) with s | s | s
      · exact Or.inr s
      · exact Or.inl s
      · exact (last y hy s).elim
    exact lim (by rw [e,h.union_successor (Model.ordinal_mem ok hx)])
  have im := (J.bounded (.allIn 1 0 (.exIn 2 0 (.mem 1 2))) (fun _ => (0 : Fin 1)) ![κ]
    (fun i => by fin_cases i; exact ku)).1 above
  obtain ⟨y,hy,xy⟩ := im κ jump
  have ord := J.ordinal ku ok
  have oy := Model.ordinal_mem ord hy
  have inc : SubsetOf r (h.successor κ) y := fun x hx => ((h.mem_successor _ _).1 hx).elim (fun e => e ▸ xy) (oy.1 κ xy x)
  exact ((h.ordinal_subset (h.successor_ordinal ok) oy).1 inc).elim (ord.1 y hy _) (fun e => e ▸ hy)

namespace TowerHistory
variable (R : RankData h) (s : M) {g : M → M} (hg : h.ClassMap g)

def height (i : M) : M := R.rank (h.opair (h.opair i (history h s hg i)) (h.opair (h.successor i) (history h s hg (h.successor i))))

theorem height_class : h.ClassMap (height R s hg) := by
  have a := h.classMap_id.pair h (history_class h s hg)
  exact (a.pair h (h.classMap_successor.comp h a)).comp h R.rank_class

private theorem at_height (i : M) :
    r (h.opair i (history h s hg i)) (R.level (height R s hg i)) ∧
      r (h.opair (h.successor i) (history h s hg (h.successor i))) (R.level (height R s hg i)) := by
  let A := h.opair i (history h s hg i)
  let B := h.opair (h.successor i) (history h s hg (h.successor i))
  let P := h.opair A B
  have mem {x : M} (hx : r x (h.upair A B)) : r (R.rank x) (R.rank P) :=
    (R.ordinal P).1 _ (R.rank_mem (show r (h.upair A B) P from h.mem_upair.2 (Or.inr rfl))) _ (R.rank_mem hx)
  exact ⟨(R.mem_level (R.ordinal P)).2 (mem (h.mem_upair.2 (Or.inl rfl))),(R.mem_level (R.ordinal P)).2 (mem (h.mem_upair.2 (Or.inr rfl)))⟩

theorem history_mem_height (i : M) : r (history h s hg i) (R.level (height R s hg i)) :=
  (pair_parts_mem (R.level_transitive (R.ordinal _)) (at_height R s hg i).1).2

/-- WVP gives agreement of the histories through κ+1, and scalar and stage records fixed below κ. -/
theorem embedding_of_modelWVP (hw : ModelWVP r classes) {b : M → M} (cb : h.ClassMap b)
    (bo : ∀ i, OrdinalIn r i → OrdinalIn r (b i)) (dom : ∀ i, OrdinalIn r i → r (height R s hg i) (b i) ∨ height R s hg i = b i) :
    ∃ a, OrdinalIn r a ∧ (∀ i, r i a → r (b i) a) ∧ ∀ z, ∃ V W j κ,
      LocalEmbedding h V W j ∧ r z V ∧ r (R.level a) V ∧ OrdinalIn r κ ∧ r κ a ∧ κ ≠ h.emptySet ∧ h.successor (h.unionSet κ) ≠ κ ∧
      (∀ x, r x (R.level κ) → h.value j x = x) ∧ r κ (h.value j κ) ∧ SubsetOf r (R.level a) W ∧
      r (R.level (height R s hg κ)) V ∧ r (history h s hg κ) (R.level (height R s hg κ)) ∧ SubsetOf r (history h s hg (h.successor κ)) (h.value j (history h s hg κ)) ∧
      ∀ i, r i κ → h.value j s = s ∧ h.value j (g i) = g i := by
  obtain ⟨a,oa,ca,step⟩ := strength_at_closure_points hw R (history_class h s hg) cb bo
  refine ⟨a,oa,ca,fun z => ?_⟩
  obtain ⟨V,W,j,κ,J,zu,va,ok,ka,ne,lim,fix,jk,contain,agree⟩ := step z
  let γ := height R s hg κ
  have og : OrdinalIn r γ := R.ordinal _
  have ga : r γ a := (dom κ ok).elim (oa.1 _ (ca κ ka) _) (fun e => by
    change r (height R s hg κ) a
    rw [e]
    exact ca κ ka)
  obtain ⟨_,vg,cu,cut⟩ := agree γ (Or.inl ga)
  obtain ⟨fst,snd⟩ := at_height R s hg κ
  have parts := pair_parts_mem J.source (J.source _ vg _ fst)
  have jump := J.successor_mem_of_limit parts.1 ok lim jk
  have hist := history_subset_image h s hg R J og ok vg cu fst snd jump cut
  refine ⟨V,W,j,κ,J,zu,va,ok,ka,ne,lim,fix,jk,contain,vg,(pair_parts_mem (R.level_transitive og) fst).2,hist,fun i hi => ?_⟩
  exact fixed_stage h s hg J hi parts.2 (fix _ ((R.mem_level ok).2 ((R.rank_ordinal (Model.ordinal_mem ok hi)).symm ▸ hi))) hist

end TowerHistory
end
end Cotorsion.GBC.Wilson
