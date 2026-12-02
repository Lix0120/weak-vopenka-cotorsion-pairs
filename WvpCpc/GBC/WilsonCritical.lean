import WvpCpc.GBC.WilsonRankTransfer

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {U W f : M}
namespace LocalEmbedding
variable (j : LocalEmbedding h U W f)
include j

theorem map_empty (e : r h.emptySet U) : h.value f h.emptySet = h.emptySet := by
  have H := j.bounded (.allIn 1 0 .falsum) (fun _ => (0 : Fin 1)) ![h.emptySet] (fun i => by fin_cases i; exact e)
  have ne : ∀ x, ¬r x (h.value f h.emptySet) := H.1 (h.not_mem_empty)
  exact h.extensional _ _ (fun t => iff_of_false (ne t) (h.not_mem_empty t))

theorem map_successor {a : M} (m : r a U) (sm : r (h.successor a) U) :
    h.value f (h.successor a) = h.successor (h.value f a) := by
  let φ : BoundedFormula := .conj (.mem 0 1) (.conj (.allIn 2 0 (.mem 2 1)) (.allIn 2 1 (.disj (.eq 2 0) (.mem 2 0))))
  let σ : ℕ → Fin 2 := fun i => if i = 0 then 0 else 1
  have H := j.bounded φ σ ![a,h.successor a] (fun i => by fin_cases i <;> assumption)
  have E : r (h.value f a) (h.value f (h.successor a)) ∧ (∀ z, r z (h.value f a) → r z (h.value f (h.successor a))) ∧
      (∀ z, r z (h.value f (h.successor a)) → z = h.value f a ∨ r z (h.value f a)) := H.1
        ⟨(h.mem_successor _ _).2 (Or.inl rfl),fun _ z => (h.mem_successor _ _).2 (Or.inr z),fun _ z => (h.mem_successor _ _).1 z⟩
  apply h.extensional
  intro z
  rw [h.mem_successor]
  exact ⟨E.2.2 z,fun e => e.elim (fun d => d ▸ E.1) (E.2.1 z)⟩

theorem ordinal {a : M} (ha : r a U) (oa : OrdinalIn r a) : OrdinalIn r (h.value f a) :=
  (j.bounded (.ordinal 0) (fun _ => (0 : Fin 1)) ![a] (fun i => by fin_cases i; exact ha)).1 oa

/-- The least rank moved by the local embedding is a limit ordinal κ and κ∈j(κ). -/
theorem critical_point (V : RankData h) {β B F : M} (oβ : OrdinalIn r β) (hu : r (V.level β) U)
    (hb : r B U) (hf : r F U) (rg : RankGraph r (V.level β) B F)
    (nontrivial : ∃ x, r x (V.level β) ∧ h.value f x ≠ x) :
    ∃ κ, OrdinalIn r κ ∧ r κ β ∧ κ ≠ h.emptySet ∧ h.successor (h.unionSet κ) ≠ κ ∧
      (∀ x, r x (V.level κ) → h.value f x = x) ∧ r κ (h.value f κ) := by
  let Bad := {i | ∃ x, r x (V.level β) ∧ V.rank x = i ∧ h.value f x ≠ x}
  let v := Expr.var (A := ℕ)
  let p : SetFormula 1 := .exIn 3 (v 1) (.conj (.pred 0 (.pair (v 3) (v 0))) (.imp (.eq (.app (v 2) (v 3)) (v 3)) .falsum))
  let σ : ℕ → Expr (Fin 3) := fun i => .var (match i with | 0 => 0 | 1 => 1 | _ => 2)
  have badC : Bad ∈ classes := by
    have H := SetFormula.comprehension h (fun _ => h.classGraph V.rank) p σ ![V.level β,f] (fun _ => V.rank_class)
    have eq : {x | p.interpret h (fun _ => h.classGraph V.rank) (fun i => SetTerm.interpret h (σ i) (Fin.cons x ![V.level β,f]))} = Bad := by
      ext i
      have E (x y : M) : h.opair x y ∈ h.classGraph V.rank ↔ y = V.rank x := (h.rel_iff _).symm.trans h.rel_classGraph
      simp [p,σ,v,SetFormula.interpret,SetFormula.exIn,SetTerm.interpret,Function.update,E,Bad,eq_comm]
      rfl
    exact eq ▸ H
  obtain ⟨x,hx,mx⟩ := nontrivial
  obtain ⟨κ,oκ,⟨z,zβ,erz,mz⟩,min⟩ := h.first_ordinal badC ⟨V.rank x,V.ordinal x,x,hx,rfl,mx⟩
  have kβ : r κ β := erz ▸ (V.mem_level oβ).1 zβ
  have fixed (x : M) (rx : r (V.rank x) κ) : h.value f x = x := by
    by_contra m
    exact min _ rx ⟨x,(V.mem_level oβ).2 (oβ.1 _ kβ _ rx),rfl,m⟩
  have uk {x : M} (rx : r (V.rank x) κ) : r x U := j.source _ hu _ ((V.mem_level oβ).2 (oβ.1 _ kβ _ rx))
  have ku := j.source _ hu κ ((V.mem_level oβ).2 ((V.rank_ordinal oκ).symm ▸ kβ))
  have zu := j.source _ hu z zβ
  have jk := j.ordinal ku oκ
  have ek : h.value f κ ≠ κ := by
    intro eq
    have rz : V.rank (h.value f z) = κ := (j.map_rank V hu hb hf rg zβ).trans ((congrArg _ erz).trans eq)
    apply mz (h.extensional _ _ ?_)
    intro t
    constructor
    · intro mt
      have rt := rz ▸ V.rank_mem mt
      exact (j.mem (uk rt) zu).2 ((fixed _ rt).symm ▸ mt)
    · intro mt
      have rt := erz ▸ V.rank_mem mt
      exact (fixed _ rt) ▸ (j.mem (uk rt) zu).1 mt
  have moved : r κ (h.value f κ) := by
    rcases h.ordinal_trichotomy oκ jk with lt | eq | lt
    · exact lt
    · exact (ek eq.symm).elim
    · have lk : r (V.rank (h.value f κ)) κ := (V.rank_ordinal jk).symm ▸ lt
      have ee := (j.mem (uk lk) ku).1 lt
      exact (h.mem_irrefl _ (fixed _ lk ▸ ee)).elim
  refine ⟨κ,oκ,kβ,fun e => ek ((congrArg (h.value f) e).trans ((j.map_empty (e ▸ ku)).trans e.symm)),fun e => ?_,fun t ht => fixed _ ((V.mem_level oκ).1 ht),moved⟩
  let a := h.unionSet κ
  have ak : r a κ := e ▸ (h.mem_successor _ _).2 (Or.inl rfl)
  have ra : r (V.rank a) κ := (V.rank_ordinal (Model.ordinal_mem oκ ak)).symm ▸ ak
  have ee := j.map_successor (uk ra) (e.symm ▸ ku)
  rw [e,fixed _ ra] at ee
  exact ek (ee.trans e)

end LocalEmbedding
end Cotorsion.GBC.Wilson
