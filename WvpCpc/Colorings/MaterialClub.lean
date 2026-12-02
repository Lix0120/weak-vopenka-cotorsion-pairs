import WvpCpc.Colorings.ISP

namespace Cotorsion.Colorings
open Set Cardinal InverseSystem.Material
universe u
variable {D : Type u}
noncomputable section

def Guessing.members (N : Guessing D) : Set (D ⊕ Set D) := Sum.elim N.points N.sets

private def materialTag : D ⊕ Set D → ZFSet.{u} := Sum.elim element code

private def tagSort : D ⊕ Set D → Bool := Sum.elim (fun _ => false) (fun _ => true)

private theorem tag_ext {a b : D ⊕ Set D} (h : materialTag a = materialTag b) (k : tagSort a = tagSort b) : a = b := by
  cases a with
  | inl x => cases b with
    | inl y => exact congrArg Sum.inl (element_injective h)
    | inr _ => contradiction
  | inr a => cases b with
    | inl _ => contradiction
    | inr b =>
      change code a = code b at h
      exact congrArg Sum.inr (by simpa only [decode_code] using congrArg (@decode D) h)

private theorem tagList_ext {a b : List (D ⊕ Set D)}
    (h : a.map materialTag = b.map materialTag) (k : a.map tagSort = b.map tagSort) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x l ih =>
    cases b with
    | nil => simp at h
    | cons y t =>
      simp only [List.map_cons,List.cons.injEq] at h k ⊢
      exact ⟨tag_ext h.1 k.1,ih h.2 k.2⟩

/-- Restrict a material guessing model to an arbitrary set and its powerset,
with closure under a given small-valued club function on both sorts. -/
theorem powerModel_of_isp {μ : Cardinal.{u}} (hm : ℵ₀ < μ) (reg : μ.IsRegular) (isp : ISP μ)
    (C : List (D ⊕ Set D) → Set (D ⊕ Set D)) (hc : ∀ l, #(C l) < μ) :
    ∃ N : Guessing D, #N.members < μ ∧ ∀ l, (∀ x ∈ l, x ∈ N.members) → C l ⊆ N.members := by
  let L (l : List ZFSet.{u}) := {v : List (D ⊕ Set D) // v.map materialTag = l}
  let K (l : List ZFSet.{u}) := ⋃ v : L l, C v.val
  have hK (l) : #(K l) < μ := by
    let j : L l → List Bool := fun t => t.val.map tagSort
    have ji : Function.Injective j := fun x y h => Subtype.ext (tagList_ext (x.prop.trans y.prop.symm) h)
    haveI : Countable (L l) := Function.Injective.countable ji
    exact (card_iUnion_lt_iff_forall_of_isRegular reg (mk_le_aleph0.trans_lt hm)).mpr (fun v => hc v.val)
  obtain ⟨N,M,_,hE,hB,_,_,closed,⟨J,g,hJ,hr⟩⟩ := model_of_isp_club hm isp
    (I := Empty) (fun i _ _ => i.elim) K hK
  have mem (z : D ⊕ Set D) : z ∈ N.members ↔ materialTag z ∈ M := by
    cases z with | inl x => exact hE x | inr a => exact hB a
  have ex (z : N.members) : ∃ i, g i = materialTag z.val := by
    change materialTag z.val ∈ range g
    rw [hr]
    exact (mem _).mp z.prop
  choose k hk using ex
  let i : N.members → J ⊕ J := fun z => if tagSort z.val then .inl (k z) else .inr (k z)
  have hi : Function.Injective i := by
    intro x y e
    unfold i at e
    cases hx : tagSort x.val <;> cases hy : tagSort y.val <;> simp only [hx,hy,Bool.false_eq_true,if_neg,
      not_false_eq_true,if_true,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at e
    all_goals first | contradiction | exact Subtype.ext (tag_ext ((hk x).symm.trans ((congrArg g e).trans (hk y))) (hx.trans hy.symm))
  refine ⟨N,(mk_le_of_injective hi).trans_lt (by simpa using add_lt_of_lt hm.le hJ hJ),?_⟩
  intro l hl z hz
  apply (mem z).mpr
  apply closed (l.map materialTag)
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact (mem v).mp (hl v hv)
  · exact mem_iUnion_of_mem (⟨l,rfl⟩ : L (l.map materialTag)) hz

end
end Cotorsion.Colorings
