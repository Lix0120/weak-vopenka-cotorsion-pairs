import WvpCpc.Wilson.Representation

namespace Cotorsion.Wilson.Hom
open Filter Set Function
universe u
noncomputable section
variable {P Q : PStructure.{u}} (h : Hom P Q)

private def witness (f g : Term.{u,u,u} P.X Q.X) : Term P.X Q.X :=
  Term.applyFinite (fun a : Fin 2 → ZFSet.{u} => Classical.epsilon (fun y => y ∈ a 1 ∧ (a 0).rank ≤ y.rank)) ![f,g]

private theorem eventually_lt_rank (f g : Term.{u,u,u} P.X Q.X) :
    (∀ᶠ r in h.assignmentUltrafilter, (f.val r).rank < (g.val r).rank) ↔
    ∃ k : Term P.X Q.X, h.modelMem (h.termClass k) (h.termClass g) ∧
      ∀ᶠ r in h.assignmentUltrafilter, (f.val r).rank ≤ (k.val r).rank := by
  constructor
  · intro hh
    let k := witness f g
    have hw : ∀ᶠ r in h.assignmentUltrafilter, k.val r ∈ g.val r ∧ (f.val r).rank ≤ (k.val r).rank := hh.mono fun r hr => Classical.epsilon_spec (ZFSet.lt_rank_iff.mp hr)
    exact ⟨k,hw.mono (fun _ => And.left),hw.mono (fun _ => And.right)⟩
  · rintro ⟨k,hk,hl⟩
    exact (((h.class_mem _ _).mp hk).and hl).mono fun r ⟨hr,hw⟩ => ZFSet.lt_rank_iff.mpr ⟨_,hr,hw⟩

private theorem lt_rank_value (f g : Term.{u,u,u} P.X Q.X) :
    (h.value f).rank < (h.value g).rank ↔
    ∃ k : Term P.X Q.X, h.modelMem (h.termClass k) (h.termClass g) ∧ (h.value f).rank ≤ (h.value k).rank := by
  rw [ZFSet.lt_rank_iff]
  constructor
  · rintro ⟨z,hz,hle⟩
    obtain ⟨m,hm,rfl⟩ := h.mem_collapse.mp hz
    obtain ⟨k,rfl⟩ := Quotient.exists_rep m
    exact ⟨k,hm,hle⟩
  · rintro ⟨k,hk,hle⟩
    exact ⟨_,h.collapse_mem_collapse.mpr hk,hle⟩

/-- Comparison of ranks commutes with the collapse of the ultrapower. -/
theorem value_ranks (f g : Term.{u,u,u} P.X Q.X) :
    ((h.value f).rank < (h.value g).rank ↔ ∀ᶠ r in h.assignmentUltrafilter, (f.val r).rank < (g.val r).rank) ∧
    ((h.value f).rank ≤ (h.value g).rank ↔ ∀ᶠ r in h.assignmentUltrafilter, (f.val r).rank ≤ (g.val r).rank) := by
  have wf := InvImage.wf h.termClass h.modelMem_wf
  induction f using wf.induction generalizing g with
  | h f ihf =>
    induction g using wf.induction with
    | h g ihg =>
      constructor
      · rw [h.lt_rank_value,h.eventually_lt_rank]
        exact exists_congr fun k => and_congr_right fun hk => (ihg k hk).2
      · simp only [← not_lt (a := (h.value g).rank),← not_lt (a := (g.val _).rank),Ultrafilter.eventually_not,
          h.lt_rank_value,h.eventually_lt_rank]
        apply not_congr
        refine exists_congr fun k => and_congr_right fun hk => ?_
        have H := (ihf k hk g).1
        simpa only [not_lt,← Ultrafilter.eventually_not] using not_congr H

def ordinalMap (α : Ordinal.{u}) := (h.embedding (ordinalSet α)).val.rank

@[simp] theorem rank_embedding (x : ZFSet.{u}) : (h.embedding x).val.rank = h.ordinalMap x.rank := by
  apply le_antisymm
  · exact (h.value_ranks (Term.const x) (Term.const (ordinalSet x.rank))).2.mpr
      (Filter.Eventually.of_forall fun _ => (rank_ordinalSet _).ge)
  · exact (h.value_ranks (Term.const (ordinalSet x.rank)) (Term.const x)).2.mpr
      (Filter.Eventually.of_forall fun _ => (rank_ordinalSet _).le)

theorem ordinalMap_strictMono : StrictMono h.ordinalMap := by
  intro α β hab
  apply (h.value_ranks (Term.const (ordinalSet α)) (Term.const (ordinalSet β))).1.mpr
  exact Filter.Eventually.of_forall fun _ => by simpa [Term.const] using hab

theorem le_ordinalMap (α : Ordinal.{u}) : α ≤ h.ordinalMap α :=
  h.ordinalMap_strictMono.id_le _

theorem mem_embedding_V {z : ZFSet.{u}} (hz : z ∈ h.target) (α : Ordinal.{u}) :
    z ∈ (h.embedding (V α)).val ↔ z.rank < h.ordinalMap α := by
  obtain ⟨x,rfl⟩ := hz
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  rw [h.embedding_val,h.collapse_mem_collapse]
  change (∀ᶠ r in h.assignmentUltrafilter, f.val r ∈ V α) ↔ (h.value f).rank < (h.value (Term.const (ordinalSet α))).rank
  rw [(h.value_ranks f (Term.const (ordinalSet α))).1]
  simp only [Term.const,rank_ordinalSet,mem_V]

@[simp] theorem embedding_mem (x y : ZFSet.{u}) : (h.embedding x).val ∈ (h.embedding y).val ↔ x ∈ y := by
  rw [h.embedding_val,h.embedding_val,h.collapse_mem_collapse,h.class_mem]
  exact Filter.eventually_const (f := h.assignmentUltrafilter.toFilter) (p := x ∈ y)

private theorem transitive_value (f : Term.{u,u,u} P.X Q.X)
    (hf : ∀ᶠ r in h.assignmentUltrafilter, (f.val r).IsTransitive) : (h.value f).IsTransitive := by
  apply ZFSet.isTransitive_iff_mem_trans.mpr
  intro z y hzy hy
  obtain ⟨v,hv,rfl⟩ := h.mem_collapse.mp hy
  obtain ⟨w,hw,rfl⟩ := h.mem_collapse.mp hzy
  obtain ⟨a,rfl⟩ := Quotient.exists_rep v
  obtain ⟨b,rfl⟩ := Quotient.exists_rep w
  apply h.collapse_mem_collapse.mpr
  exact (hf.and ((h.class_mem _ _).mp hv) |>.and ((h.class_mem _ _).mp hw)).mono
    (fun _ ⟨⟨ht,h₁⟩,h₂⟩ => ZFSet.isTransitive_iff_mem_trans.mp ht h₂ h₁)

private theorem ordinal_value (f : Term.{u,u,u} P.X Q.X)
    (hf : ∀ᶠ r in h.assignmentUltrafilter, (f.val r).IsOrdinal) : (h.value f).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr
  refine ⟨h.transitive_value _ (hf.mono fun _ h => h.isTransitive),?_⟩
  intro z hz
  obtain ⟨v,hv,rfl⟩ := h.mem_collapse.mp hz
  obtain ⟨k,rfl⟩ := Quotient.exists_rep v
  exact h.transitive_value k ((hf.and ((h.class_mem _ _).mp hv)).mono fun _ ⟨ht,hm⟩ => (ht.mem hm).isTransitive)

theorem ordinalSet_isOrdinal (α : Ordinal.{u}) : (ordinalSet α).IsOrdinal := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    constructor
    · intro x hx y hy
      obtain ⟨ξ,hξ,rfl⟩ := mem_ordinalSet_iff.mp hx
      obtain ⟨η,hη,rfl⟩ := mem_ordinalSet_iff.mp hy
      exact ordinalSet_mem_iff.mpr (hη.trans hξ)
    · intro x hx
      obtain ⟨ξ,hξ,rfl⟩ := mem_ordinalSet_iff.mp hx
      exact ih ξ hξ

theorem ordinal_eq_ordinalSet_rank (x : ZFSet.{u}) (hx : x.IsOrdinal) : x = ordinalSet x.rank := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      exact mem_ordinalSet_iff.mpr ⟨z.rank,ZFSet.rank_lt_of_mem hz,(ih z hz (hx.mem hz)).symm⟩
    · intro hz
      obtain ⟨ξ,hξ,rfl⟩ := mem_ordinalSet_iff.mp hz
      obtain ⟨y,hy,hle⟩ := ZFSet.lt_rank_iff.mp hξ
      have eq := ih y hy (hx.mem hy)
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact hx.isTransitive y hy (eq.symm ▸ ordinalSet_mem_iff.mpr hlt)
      · exact eq ▸ hy

theorem embedding_ordinalSet (α : Ordinal.{u}) :
    (h.embedding (ordinalSet α)).val = ordinalSet (h.ordinalMap α) :=
  ordinal_eq_ordinalSet_rank _ (h.ordinal_value _ (Filter.Eventually.of_forall fun _ => ordinalSet_isOrdinal α))

end
end Cotorsion.Wilson.Hom
