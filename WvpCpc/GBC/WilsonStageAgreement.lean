import WvpCpc.GBC.WilsonStageEmbedding

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace LocalEmbedding
variable {U W j : M} (J : LocalEmbedding h U W j)
include J

theorem image_not_mem {x : M} (hx : r x U) : ¬ r (h.value j x) x := by
  intro m
  let S := {z | r z U ∧ r (h.value j z) z}
  have cl : S ∈ classes := h.class_conj (h.classMap_id.membership h (h.classMap_const U))
    ((Model.ClassMap.apply h (h.classMap_const j) h.classMap_id).membership h h.classMap_id)
  obtain ⟨t,mt,least⟩ := h.class_foundation cl ⟨x,hx,m⟩
  have iu := J.source _ mt.1 _ mt.2
  exact least _ mt.2 ⟨iu,(J.mem iu mt.1).1 mt.2⟩

theorem ordinal_subset_image {a : M} (hu : r a U) (oa : OrdinalIn r a) : SubsetOf r a (h.value j a) := by
  rcases h.ordinal_trichotomy oa (J.ordinal hu oa) with lt | eq | back
  · exact (J.ordinal hu oa).1 _ lt
  · exact fun _ z => eq ▸ z
  · exact (J.image_not_mem hu back).elim

theorem mem_image_level (R : RankData h) {b γ B F x : M} (og : OrdinalIn r γ)
    (hu : r (R.level b) U) (gu : r γ U) (vu : r (R.level γ) U) (bu : r B U) (fu : r F U)
    (rg : RankGraph r (R.level b) B F) (hx : r x (h.value j (R.level b))) (xg : r x (R.level γ)) :
    r x (h.value j (R.level γ)) := by
  let φ : BoundedFormula := .allIn 5 0 (.allIn 6 1 (.imp (.entry 2 5 6) (.imp (.mem 6 3) (.mem 5 4))))
  let ρ (i : ℕ) : Fin 5 := Fin.ofNat' 5 i
  let p : Fin 5 → M := ![R.level b,B,F,γ,R.level γ]
  have source : φ.holds r (p ∘ ρ) := by
    change ∀ z, r z (R.level b) → ∀ t, r t B → GraphEntry r F z t → (r t γ → r z (R.level γ))
    intro z hz t ht et
    rw [R.unique_rank rg hz ht et]
    exact (R.mem_level og).2
  have m := (J.bounded φ ρ p (fun i => by fin_cases i <;> assumption)).1 source
  have rg' := J.map_rankGraph hu bu fu rg
  obtain ⟨t,ht,et⟩ := rg'.2.1 x hx
  have e := R.unique_rank rg' hx ht et
  exact (m x hx t ht et) (e.symm ▸ J.ordinal_subset_image gu og _ ((R.mem_level og).1 xg))

theorem compare_cuts (R : RankData h) {C : Set M} (hc : C ∈ classes) {a b : M} (ob : OrdinalIn r b)
    (ab : r a b ∨ a = b) (vu : r (R.level a) U) (au : r (R.cut hc a) U) (bu : r (R.cut hc b) U) :
    ∀ x, r x (h.value j (R.level a)) → (r x (h.value j (R.cut hc a)) ↔ r x (h.value j (R.cut hc b))) := by
  let φ : BoundedFormula := .allIn 3 0 (.conj (.imp (.mem 3 1) (.mem 3 2)) (.imp (.mem 3 2) (.mem 3 1)))
  let ρ (i : ℕ) : Fin 3 := Fin.ofNat' 3 i
  let v : Fin 3 → M := ![R.level a,R.cut hc a,R.cut hc b]
  have m : φ.holds r (v ∘ ρ) := by
    change ∀ x, r x (R.level a) → (r x (R.cut hc a) → r x (R.cut hc b)) ∧ (r x (R.cut hc b) → r x (R.cut hc a))
    intro x hx
    simp only [R.mem_cut hc]
    exact ⟨fun p => ⟨R.level_mono ob ab _ hx,p.2⟩,fun p => ⟨hx,p.2⟩⟩
  intro x hx
  have e := (J.bounded φ ρ v (fun i => by fin_cases i <;> assumption)).1 m x hx
  exact ⟨e.1,e.2⟩

theorem stage_agrees (R : RankData h) {C : Set M} (hc : C ∈ classes) {a b γ B F : M} (oa : OrdinalIn r a)
    (ob : OrdinalIn r b) (og : OrdinalIn r γ) (ga : r γ a ∨ γ = a) (gu : r γ U) (vg : r (R.level γ) U)
    (vb : r (R.level b) U) (cg : r (R.cut hc γ) U) (cb : r (R.cut hc b) U) (hB : r B U) (hF : r F U)
    (rg : RankGraph r (R.level b) B F) (contain : SubsetOf r (R.level a) (h.value j (R.level b)))
    (cut : ∀ x, r x (R.level a) → (r x (h.value j (R.cut hc b)) ↔ x ∈ C)) :
    ∀ x, r x (R.level γ) → (r x (h.value j (R.cut hc γ)) ↔ x ∈ C) := by
  intro x hx
  have ax := R.level_mono oa ga _ hx
  apply Iff.trans _ (cut x ax)
  rcases h.ordinal_trichotomy og ob with gb | e | bg
  · exact J.compare_cuts R hc ob (Or.inl gb) vg cg cb x (J.mem_image_level R og vb gu vg hB hF rg (contain _ ax) hx)
  · rw [e]
  · exact (J.compare_cuts R hc og (Or.inl bg) vb cb cg x (contain _ ax)).symm

end LocalEmbedding
/-- Wilson's local strength conclusion at the closure stages, with agreement on every smaller cut. -/
theorem strength_at_closure_points (hw : ModelWVP r classes) (R : RankData h) {C : Set M} (hc : C ∈ classes)
    {f : M → M} (cf : h.ClassMap f) (fo : ∀ i, OrdinalIn r i → OrdinalIn r (f i)) :
    ∃ a, OrdinalIn r a ∧ (∀ i, r i a → r (f i) a) ∧
      ∀ z, ∃ V W j κ, LocalEmbedding h V W j ∧ r z V ∧ r (R.level a) V ∧
        OrdinalIn r κ ∧ r κ a ∧ κ ≠ h.emptySet ∧ h.successor (h.unionSet κ) ≠ κ ∧
        (∀ x, r x (R.level κ) → h.value j x = x) ∧ r κ (h.value j κ) ∧ SubsetOf r (R.level a) W ∧
        ∀ γ, (r γ a ∨ γ = a) → r γ V ∧ r (R.level γ) V ∧ r (R.cut hc γ) V ∧
          ∀ x, r x (R.level γ) → (r x (h.value j (R.cut hc γ)) ↔ x ∈ C) := by
  obtain ⟨a,b,oa,ob,ca,_,emb⟩ := stage_embedding_of_modelWVP hw R hc cf fo
  obtain ⟨B,F,rg,_⟩ := R.rank_graph (R.level_transitive ob)
  refine ⟨a,oa,ca,fun z => ?_⟩
  let succ := h.successor a
  let P : Fin 6 → M := ![z,succ,B,F,h.classImage R.level_class succ,h.classImage (R.cut_class hc) succ]
  let S := h.finiteUnion (fun i => h.upair (P i) (P i))
  obtain ⟨V,W,j,κ,J,sv,va,vb,cb,ok,ka,ne,lim,fix,mk,contain,agree⟩ := emb S
  have pv (i : Fin 6) : r (P i) V :=
    J.source _ sv _ ((h.mem_finiteUnion _ _).2 ⟨i,h.mem_upair.2 (Or.inl rfl)⟩)
  refine ⟨V,W,j,κ,J,pv 0,va,ok,ka,ne,lim,fix,mk,fun x hx => J.target _ (h.value_mem J.func vb) _ (contain x hx),?_⟩
  intro γ ga
  have gs : r γ succ := (h.mem_successor _ _).2 ga.symm
  have gu : r γ V := J.source _ (pv 1) γ gs
  have vg : r (R.level γ) V := J.source _ (pv 4) _ ((h.mem_classImage R.level_class succ _).2 ⟨γ,gs,rfl⟩)
  have cg : r (R.cut hc γ) V := J.source _ (pv 5) _ ((h.mem_classImage (R.cut_class hc) succ _).2 ⟨γ,gs,rfl⟩)
  have og : OrdinalIn r γ := ga.elim (Model.ordinal_mem oa) (fun e => e ▸ oa)
  exact ⟨gu,vg,cg,J.stage_agrees R hc oa ob og ga gu vg vb cg cb (pv 2) (pv 3) rg contain agree⟩

end
end Cotorsion.GBC.Wilson
