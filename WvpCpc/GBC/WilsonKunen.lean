import WvpCpc.GBC.WilsonFixedHull
import WvpCpc.GBC.WilsonTowerHistory

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

private theorem components {Z : M} (tr : TransitiveSet r Z) {n : ℕ} (v : Fin n → M) (p : r (Term.pack h v) Z) : ∀ i, r (v i) Z := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    obtain ⟨a,b⟩ := pair_parts_mem tr (show r (h.opair (v 0) (Term.pack h (Fin.tail v))) Z from p)
    exact fun i => Fin.cases a (fun j => ih (Fin.tail v) b j) i

set_option maxHeartbeats 1400000 in
/-- The local Kunen bound on fixed ordinals at a critical point. -/
theorem kunen_bound (R : RankData h) : ∃ B : M → M, h.ClassMap B ∧ (∀ δ, OrdinalIn r (B δ)) ∧
    ∀ δ, OrdinalIn r δ → ∀ {U W j}, LocalEmbedding h U W j →
      SubsetOf r (R.level (B δ)) U → SubsetOf r (R.level (B δ)) W → h.value j δ = δ →
      ∀ κ, OrdinalIn r κ → r κ U → r κ (h.value j κ) → (∀ i, r i κ → h.value j i = i) → r δ κ := by
  obtain ⟨N⟩ := naturalNumbers_exist h
  obtain ⟨g,cg,sg⟩ := PowerSequence.uniform N
  let f := g ∘ h.successor
  have cf : h.ClassMap f := h.classMap_successor.comp h cg
  let X (δ : M) := PowerSequence.hull h (f δ)
  have cX : h.ClassMap X := (cf.comp h h.classMap_range).comp h h.classMap_unionSet
  let G (δ : M) := h.functions (X δ) (X δ)
  let S (δ : M) := h.functions N.set (X δ)
  let ops (δ : M) := h.functions (S δ) (X δ)
  have cs : h.ClassMap S := ModelOps.classMap_functions h (h.classMap_const _) cX
  let v : Fin 9 → M → M := ![id,h.successor,fun _ => N.set,f,X,h.range ∘ f,G,S,ops]
  have cv : ∀ i, h.ClassMap (v i) := by
    intro i
    fin_cases i
    · exact h.classMap_id
    · exact h.classMap_successor
    · exact h.classMap_const _
    · exact cf
    · exact cX
    · exact cf.comp h h.classMap_range
    · exact ModelOps.classMap_functions h cX cX
    · exact cs
    · exact ModelOps.classMap_functions h cs cX
  let p (δ : M) := Term.pack h (fun i => v i δ)
  let B (δ : M) := h.successor (R.rank (p δ))
  have bo (δ : M) := h.successor_ordinal (R.ordinal (p δ))
  have data {δ Z : M} (tr : TransitiveSet r Z) (inc : SubsetOf r (R.level (B δ)) Z) : ∀ i, r (v i δ) Z :=
    components tr (fun i => v i δ) (inc _ ((R.mem_level (bo δ)).2 ((h.mem_successor _ _).2 (Or.inl rfl))))
  refine ⟨B,((Term.pack_class h v cv).comp h R.rank_class).comp h h.classMap_successor,bo,?_⟩
  intro δ od U W j J u w dfix κ ok ku moved fixed
  let a := data J.source u
  let b := data J.target w
  have ps : PowerSequence N (h.successor δ) (f δ) := sg _
  have fixd : h.value j (h.successor δ) = h.successor δ := (J.map_successor (a 0) (a 1)).trans (congrArg h.successor dfix)
  have fix : h.value j (X δ) = X δ := J.fixed_hull ps (a 2) (a 3) (a 5) (b 5) (a 4) fixd
  have fx : IsFunction r (X δ) (X δ) (h.restrict j (X δ)) := h.restrict_function (fun x hx =>
    fix ▸ (J.mem (J.source _ (a 4) _ hx) (a 4)).1 hx)
  obtain ⟨F,jf⟩ := ps.jonsson (h.successor_ordinal od).1
  have onto := J.onto_of_jonsson jf (a 4) (a 2) (a 6) (a 7) (J.source _ (a 8) _ (h.mem_functions.2 jf.func))
    fix (J.fixed_omega N (a 2)) (J.fixed_nat N (a 2)) (J.target _ (b 6) _ (h.mem_functions.2 fx))
  rcases h.ordinal_trichotomy od ok with dκ | e | κd
  · exact dκ
  all_goals
    have kd : r κ (h.successor δ) := (h.mem_successor _ _).2 (by first | exact Or.inl e.symm | exact Or.inr κd)
    have kx := ps.mem_hull.2 ⟨_,N.zero,ps.zero ▸ kd⟩
    obtain ⟨t,tx,et⟩ := onto κ kx
    have tu := J.source _ (a 4) _ tx
    have to' : OrdinalIn r t := (J.bounded (.ordinal 0) (fun _ => (0 : Fin 1)) ![t] (fun i => by fin_cases i; exact tu)).2 (show OrdinalIn r (h.value j t) from et ▸ ok)
    rcases h.ordinal_trichotomy to' ok with tk | tk | kt
    · exact ((h.mem_irrefl _ (show r t t from ((fixed t tk).symm.trans et) ▸ tk))).elim
    · subst t
      rw [et] at moved
      exact (h.mem_irrefl _ moved).elim
    · have conflict := (J.mem ku tu).1 kt
      rw [et] at conflict
      exact (h.mem_irrefl _ (ok.1 _ conflict _ moved)).elim

end Cotorsion.GBC.Wilson
