import WvpCpc.Wilson.Rank

namespace Cotorsion.Wilson
open Filter Set Function
universe u
noncomputable section

theorem rank_V (α : Ordinal.{u}) : (V α).rank = α := by
  apply le_antisymm (ZFSet.rank_le_iff.mpr (fun _ h => (mem_V _ _).mp h))
  by_contra! l
  have h := (mem_V α (ordinalSet (V α).rank)).mpr (by simpa using l)
  simpa using ZFSet.rank_lt_of_mem h

private theorem stageMaterial (C : Set ZFSet.{u}) (α : Ordinal.{u}) (x : carrier α) (z : ZFSet.{u}) :
    z ∈ material α x ↔ ∃ t, (stage C α).E t x ∧ material α t = z := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := exists_material (V_transitive α _ (material_mem α x) h)
    exact ⟨t,show material α t ∈ material α x from ht.symm ▸ h,ht⟩
  · rintro ⟨t,h,rfl⟩
    exact h

private theorem range_material (α : Ordinal.{u}) : ZFSet.range (material α) = V α := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨v,e⟩ => e ▸ material_mem α v,exists_material⟩

namespace Hom
variable {C : Set ZFSet.{u}} {α β : Ordinal.{u}} (h : Hom (stage C α) (stage C β))

theorem stage_contains {x : ZFSet.{u}} (hx : x ∈ V β) : x ∈ (h.embedding (V α)).val := by
  obtain ⟨y,rfl⟩ := exists_material hx
  rw [← range_material]
  exact h.contains_seed (material α) (material β) (stageMaterial C α) (stageMaterial C β) y

theorem stage_cut {x : ZFSet.{u}} (hx : x ∈ V β) :
    x ∈ (h.embedding ((V α).sep (· ∈ C))).val ↔ x ∈ C := by
  obtain ⟨y,rfl⟩ := exists_material hx
  have E := h.eval_map (fun _ : Fin 1 => y) (words (stage C α).point)
  rw [h.point] at E
  have ey : (⟨1,fun _ : Fin 1 => y⟩ : Word (carrier β)) ∈ words (stage C β).point ↔ material β y ∈ C :=
    ⟨fun hy => hy 0,fun hy _ => hy⟩
  rw [ey] at E
  conv_lhs => rw [← h.collapse_seed (material α) (material β) (stageMaterial C α) (stageMaterial C β) y,
      h.embedding_val,h.collapse_mem_collapse]
  change (∀ᶠ r : (stage C β).X → (stage C α).X in h.assignmentUltrafilter, material α (r y) ∈ (V α).sep (· ∈ C)) ↔ _
  rw [E]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro r
  exact ⟨fun hm _ => (ZFSet.mem_sep.mp hm).2,fun hw => ZFSet.mem_sep.mpr ⟨material_mem α _,hw 0⟩⟩

private theorem compare_cut {γ δ : Ordinal.{u}} (hle : γ ≤ δ) {x : ZFSet.{u}} (hx : x ∈ (h.embedding (V γ)).val) :
    x ∈ (h.embedding ((V γ).sep (· ∈ C))).val ↔ x ∈ (h.embedding ((V δ).sep (· ∈ C))).val := by
  obtain ⟨v,rfl⟩ := h.target_transitive (h.embedding (V γ)).2 hx
  obtain ⟨f,rfl⟩ := Quotient.exists_rep v
  rw [h.embedding_val,h.collapse_mem_collapse] at hx
  rw [h.embedding_val,h.embedding_val,h.collapse_mem_collapse,h.collapse_mem_collapse]
  change (∀ᶠ r in h.assignmentUltrafilter, f.val r ∈ (V γ).sep (· ∈ C)) ↔
    ∀ᶠ r in h.assignmentUltrafilter, f.val r ∈ (V δ).sep (· ∈ C)
  constructor
  · exact fun hm => hm.mono fun _ hr => ZFSet.mem_sep.mpr ⟨V_mono hle (ZFSet.mem_sep.mp hr).1,(ZFSet.mem_sep.mp hr).2⟩
  · exact fun hm => (hx.and hm).mono fun _ ⟨ha,hr⟩ => ZFSet.mem_sep.mpr ⟨ha,(ZFSet.mem_sep.mp hr).2⟩

theorem stage_agrees {γ : Ordinal.{u}} (hγ : γ ≤ β) {x : ZFSet.{u}} (hx : x ∈ V γ) :
    x ∈ (h.embedding ((V γ).sep (· ∈ C))).val ↔ x ∈ C := by
  have hxβ := V_mono hγ hx
  apply Iff.trans _ (h.stage_cut hxβ)
  rcases le_total γ α with hle | hle
  · apply h.compare_cut hle
    apply (h.mem_embedding_V (h.target_transitive (h.embedding (V α)).2 (h.stage_contains hxβ)) _).mpr
    exact ((mem_V _ _).mp hx).trans_le (h.le_ordinalMap _)
  · exact (h.compare_cut hle (h.stage_contains hxβ)).symm

private def incl (hle : β ≤ α) (x : carrier β) : carrier α :=
  equivShrink _ ⟨material β x,V_mono hle (material_mem β x)⟩

private theorem incl_material (hle : β ≤ α) (x : carrier β) : material α (incl hle x) = material β x :=
  congrArg Subtype.val ((equivShrink _).symm_apply_apply _)

theorem moved_in_stage (hne : ∀ e : β ≤ α, h ≠ stageRestriction C e) :
    ∃ x ∈ V β, (h.embedding x).val ≠ x := by
  classical
  by_contra! fixed
  have hle : β ≤ α := by
    by_contra! lt
    have hv : V α ∈ V β := (mem_V _ _).mpr ((rank_V α).trans_lt lt)
    exact ZFSet.mem_irrefl _ (fixed _ hv ▸ h.stage_contains hv)
  apply hne hle
  apply Hom.ext
  funext A
  ext ⟨n,b⟩
  rw [h.eval_map]
  change (∀ᶠ r : (stage C β).X → (stage C α).X in h.assignmentUltrafilter, (⟨n,r ∘ b⟩ : Word (carrier α)) ∈ A) ↔
    (⟨n,incl hle ∘ b⟩ : Word (carrier α)) ∈ A
  have coord (y : carrier β) : ∀ᶠ r : (stage C β).X → (stage C α).X in h.assignmentUltrafilter, r y = incl hle y := by
    have H := (h.collapse_seed (material α) (material β) (stageMaterial C α) (stageMaterial C β) y).trans
      (fixed (material β y) (material_mem β y)).symm
    have E := h.collapse_injective H
    have ea : ∀ᶠ r : (stage C β).X → (stage C α).X in h.assignmentUltrafilter, material α (r y) = material β y :=
      (h.class_eq _ _).mp E
    exact ea.mono fun r er => (material α).injective (er.trans (incl_material hle y).symm)
  have allc := Filter.eventually_all.mpr (fun k : Fin n => coord (b k))
  rw [← Filter.eventually_const (f := h.assignmentUltrafilter.toFilter) (p := (⟨n,incl hle ∘ b⟩ : Word (carrier α)) ∈ A)]
  apply Filter.eventually_congr
  exact allc.mono fun r hr => (funext hr : r ∘ b = incl hle ∘ b) ▸ Iff.rfl

/-- Wilson, Claim 2.9. A nontrivial pointed morphism gives a critical point
below β and witnesses strength through β. -/
theorem strength_of_nontrivial (hne : ∀ e : β ≤ α, h ≠ stageRestriction C e) :
    ∃ κ < β, ∀ γ ≤ β, Nonempty (StrongWitness C κ γ) := by
  classical
  obtain ⟨x,hx,hm⟩ := h.moved_in_stage hne
  let S : Set Ordinal.{u} := {ξ | ∃ z : ZFSet.{u}, z.rank = ξ ∧ (h.embedding z).val ≠ z}
  obtain ⟨κ,hκ,minimal⟩ := wellFounded_lt.has_min S ⟨x.rank,x,rfl,hm⟩
  obtain ⟨z,hz,hmz⟩ := hκ
  have hkβ : κ < β := (le_of_not_gt (minimal _ ⟨x,rfl,hm⟩)).trans_lt ((mem_V _ _).mp hx)
  have fix (v : ZFSet.{u}) (hv : v ∈ V κ) : (h.embedding v).val = v := by
    by_contra hn
    exact minimal v.rank ⟨v,rfl,hn⟩ ((mem_V _ _).mp hv)
  have moved : κ < h.ordinalMap κ := by
    by_contra! hle
    have eq := le_antisymm hle (h.le_ordinalMap κ)
    have hr : (h.embedding z).val.rank = κ := by rw [h.rank_embedding,hz,eq]
    apply hmz
    apply ZFSet.ext
    intro a
    constructor
    · intro ha
      have fa := fix a ((mem_V _ _).mpr ((ZFSet.rank_lt_of_mem ha).trans_eq hr))
      exact (h.embedding_mem a z).mp (fa.symm ▸ ha)
    · intro ha
      have fa := fix a ((mem_V _ _).mpr ((ZFSet.rank_lt_of_mem ha).trans_eq hz))
      exact fa ▸ (h.embedding_mem a z).mpr ha
  refine ⟨κ,hkβ,fun γ hγ => ⟨⟨h.target,fun {_ _} hy hx => h.target_transitive hy hx,h.embedding,fix,?_,?_,?_⟩⟩⟩
  · rw [h.embedding_ordinalSet]
    exact ordinalSet_mem_iff.mpr moved
  · intro a ha
    exact h.target_transitive (h.embedding (V α)).2 (h.stage_contains (V_mono hγ ha))
  · exact fun a ha => h.stage_agrees hγ ha

end Hom
end
end Cotorsion.Wilson
