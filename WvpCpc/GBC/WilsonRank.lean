import WvpCpc.GBC.WilsonCollapse
import WvpCpc.GBC.FirstStage

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

/-- The cumulative hierarchy and the rank class of the model. -/
structure RankData where
  level : M → M
  rank : M → M
  level_class : h.ClassMap level
  rank_class : h.ClassMap rank
  ordinal : ∀ x, OrdinalIn r (rank x)
  step : ∀ a, OrdinalIn r a → ∀ x, r x (level a) ↔ ∃ i, r i a ∧ SubsetOf r x (level i)
  least : ∀ x, SubsetOf r x (level (rank x)) ∧ ∀ i, r i (rank x) → ¬ SubsetOf r x (level i)

private def rankFormula : SetFormula 1 :=
  let w := Expr.var (A := ℕ)
  let bound (i : ℕ) := SetFormula.ex 3 (.conj (.pred 0 (.pair (w i) (w 3))) (.allIn 4 (w 1) (.mem (w 4) (w 3))))
  .conj (bound 0) (.allIn 2 (w 0) (.imp (bound 2) .falsum))

theorem rankData_exists : Nonempty (RankData h) := by
  obtain ⟨H,hH,hh⟩ := h.cumulativeHierarchy
  let V := h.classValue H
  have cV : h.ClassMap V := h.classMap_classValue hH (fun x _ _ hy hz => (hh.total x (h.hierarchy_index hh hy)).unique hy hz)
  have v (i : M) (oi : OrdinalIn r i) : Rel r H i (V i) := h.classValue_rel (hh.total i oi).exists
  have eqv {i t : M} (ht : Rel r H i t) : t = V i := (hh.total i (h.hierarchy_index hh ht)).unique ht (v _ (h.hierarchy_index hh ht))
  let B (x i : M) := ∃ t, Rel r H i t ∧ SubsetOf r x t
  have ex (x : M) : ∃ i, B x i := by
    obtain ⟨a,t,hat,xt⟩ := h.hierarchy_covers hH hh x
    obtain ⟨i,_,w,hi,hx⟩ := (hh.step a (h.hierarchy_index hh hat) _ hat _).1 xt
    exact ⟨i,w,hi,hx⟩
  have BC (x : M) : {i | B x i} ∈ classes := by
    let φ := Elementary.ex ((Elementary.relation (k:=1) (n:=3) 0 1 0).conj (.subsetOf 2 0))
    have S := h.comprehension φ (fun _ => H) (fun _ => hH) ![x]
    have e : φ.classOf r (fun _ => H) ![x] = {i | B x i} := by ext i; simp [φ,Elementary.classOf,B]; rfl
    exact e ▸ S
  let F := {z | ∃ x i, z = h.opair x i ∧ B x i ∧ ∀ k, r k i → ¬ B x k}
  have mF : F ∈ classes := by
    let σ : ℕ → Expr (Fin 2) := fun n => .var (if n = 0 then 0 else 1)
    apply h.graph_of_formula rankFormula (fun _ => H) (fun _ => hH) σ Fin.elim0
    intro x i
    simp [rankFormula,SetFormula.interpret,SetFormula.allIn,SetTerm.interpret,Function.update,σ,B,SubsetOf,h.rel_iff]
  have rf (x i : M) : Rel r F x i ↔ B x i ∧ ∀ k, r k i → ¬ B x k := by
    rw [h.rel_iff]
    exact ⟨fun ⟨a,b,e,H⟩ => by obtain ⟨rfl,rfl⟩ := h.opair_inj e; exact H,fun H => ⟨x,i,rfl,H⟩⟩
  obtain ⟨rank,cR,pick⟩ := h.choiceMap mF
  have R (x : M) : B x (rank x) ∧ ∀ k, r k (rank x) → ¬ B x k := by
    apply (rf x _).1 (pick _ ?_)
    obtain ⟨i,hi,m⟩ := h.class_foundation (BC x) (ex x)
    exact ⟨i,(rf _ _).2 ⟨hi,m⟩⟩
  have ord (x : M) : OrdinalIn r (rank x) := let ⟨_,t,_⟩ := (R x).1; h.hierarchy_index hh t
  refine ⟨⟨V,rank,cV,cR,ord,fun a oa x => (hh.step _ oa _ (v a oa) x).trans ?_,fun x => ?_⟩⟩
  · exact exists_congr fun i => and_congr_right fun hi =>
      ⟨fun ⟨t,ht,sub⟩ => eqv ht ▸ sub,fun sub => ⟨_,v i (Model.ordinal_mem oa hi),sub⟩⟩
  · obtain ⟨⟨t,ht,sub⟩,min⟩ := R x
    exact ⟨eqv ht ▸ sub,fun i hi sub => min i hi ⟨_,v i (Model.ordinal_mem (ord x) hi),sub⟩⟩

namespace RankData
variable {h} (V : RankData h)

theorem mem_level {a x : M} (oa : OrdinalIn r a) : r x (V.level a) ↔ r (V.rank x) a := by
  rw [V.step _ oa]
  constructor
  · rintro ⟨i,ia,sub⟩
    rcases h.ordinal_trichotomy (V.ordinal x) (Model.ordinal_mem oa ia) with e | e | e
    · exact oa.1 _ ia _ e
    · exact e ▸ ia
    · exact ((V.least x).2 i e sub).elim
  · exact fun m => ⟨_,m,(V.least x).1⟩

theorem rank_mem {x y : M} (xy : r x y) : r (V.rank x) (V.rank y) := (V.mem_level (V.ordinal y)).1 ((V.least y).1 x xy)

theorem rank_spec (x t : M) : r t (V.rank x) ↔ ∃ y, r y x ∧ (r t (V.rank y) ∨ t = V.rank y) := by
  constructor
  · intro m
    have nt := (V.least x).2 t m
    by_contra! ne
    apply nt
    intro y hy
    apply (V.mem_level (Model.ordinal_mem (V.ordinal x) m)).2
    rcases h.ordinal_trichotomy (V.ordinal y) (Model.ordinal_mem (V.ordinal x) m) with e | e | e
    · exact e
    · exact ((ne y hy).2 e.symm).elim
    · exact ((ne y hy).1 e).elim
  · rintro ⟨y,hy,hy'⟩
    exact hy'.elim (fun e => (V.ordinal x).1 _ (V.rank_mem hy) _ e) (fun e => e ▸ V.rank_mem hy)

theorem rank_ordinal {a : M} (oa : OrdinalIn r a) : V.rank a = a := by
  let Bad := {i | V.rank i ≠ i}
  have B : Bad ∈ classes := by
    let p := Elementary.neg (Elementary.relation (k:=1) (n:=1) 0 0 0)
    have H := h.comprehension p (fun _ => h.classGraph V.rank) (fun _ => V.rank_class) Fin.elim0
    have eq : p.classOf r (fun _ => h.classGraph V.rank) Fin.elim0 = Bad := by
      ext i; change _ ↔ V.rank i ≠ i
      simp [p,Elementary.classOf,h.rel_classGraph,eq_comm]
    exact eq ▸ H
  by_contra bad
  obtain ⟨i,oi,ne,min⟩ := h.first_ordinal B ⟨a,oa,bad⟩
  apply ne
  apply h.extensional
  intro k
  rw [V.rank_spec]
  constructor
  · rintro ⟨y,hi,m⟩
    have yfix : V.rank y = y := not_not.1 (min y hi)
    rw [yfix] at m
    exact m.elim (oi.1 _ hi _) (fun e => e ▸ hi)
  · intro hi
    exact ⟨k,hi,Or.inr (not_not.1 (min _ hi)).symm⟩

end RankData
end
end Cotorsion.GBC.Wilson
