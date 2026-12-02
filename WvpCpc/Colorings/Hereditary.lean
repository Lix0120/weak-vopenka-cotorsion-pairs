import WvpCpc.Colorings.ISP

namespace Cotorsion.Colorings
open Set Cardinal InverseSystem.Material Wilson
universe u
noncomputable section

private theorem member_range (x : ZFSet.{u}) : ZFSet.range (memberVal x) = x := by
  ext y
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨i,h⟩ => h ▸ memberVal_mem x i,exists_memberVal⟩

theorem members_card_le {x y : ZFSet.{u}} (h : x ⊆ y) : #(Members x) ≤ #(Members y) := by
  choose f hf using fun a : Members x => exists_memberVal (h (memberVal_mem x a))
  exact mk_le_of_injective (f := f) (fun a b e => (memberVal x).injective ((hf a).symm.trans ((congrArg (memberVal y) e).trans (hf b))))

theorem hereditary_rank {θ : Cardinal.{u}} (reg : θ.IsRegular) {x : ZFSet.{u}} (hx : x ∈ hereditary θ) :
    x.rank < θ.ord := by
  obtain ⟨t,ht,hxt,size⟩ := hx
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    suffices H : (ZFSet.range (memberVal x)).rank < θ.ord by rwa [member_range] at H
    rw [ZFSet.rank_range]
    apply iSup_lt_ord_of_isRegular reg ((members_card_le (ht _ hxt)).trans_lt size)
    intro i
    exact (Cardinal.isLimit_ord reg.aleph0_le).succ_lt (ih _ (memberVal_mem _ i) (ht.mem_trans (memberVal_mem _ i) hxt))

theorem hereditary_subset {θ : Cardinal.{u}} (reg : θ.IsRegular) {x y : ZFSet.{u}} (hx : x ∈ hereditary θ)
    (hy : y ⊆ x) : y ∈ hereditary θ := by
  obtain ⟨t,ht,hxt,sz⟩ := hx
  let t' := insert y t
  have size : #(Members t') ≤ #(Members t ⊕ PUnit.{u+1}) := by
    let f := Sum.elim (memberVal t) (fun _ : PUnit.{u+1} => y)
    have ex (a : Members t') : ∃ i, f i = memberVal t' a := by
      obtain h|h := ZFSet.mem_insert_iff.mp (memberVal_mem t' a)
      · exact ⟨Sum.inr ⟨⟩,h.symm⟩
      · obtain ⟨k,hk⟩ := exists_memberVal h
        exact ⟨Sum.inl k,hk⟩
    choose g hg using ex
    exact mk_le_of_injective (f := g) (fun a b h => (memberVal t').injective ((hg a).symm.trans ((congrArg f h).trans (hg b))))
  refine ⟨t',?_,ZFSet.mem_insert _ _,size.trans_lt ?_⟩
  · intro a ha b hb
    rcases ZFSet.mem_insert_iff.mp ha with rfl|ha
    · exact ZFSet.mem_insert_of_mem _ (ht.mem_trans (hy hb) hxt)
    · exact ZFSet.mem_insert_of_mem _ (ht.mem_trans hb ha)
  · simpa using add_lt_of_lt reg.aleph0_le sz (one_lt_aleph0.trans_le reg.aleph0_le)

def hereditarySet (θ : Cardinal.{u}) := (V θ.ord).sep (· ∈ hereditary θ)

theorem mem_hereditarySet {θ : Cardinal.{u}} (reg : θ.IsRegular) {x : ZFSet.{u}} :
    x ∈ hereditarySet θ ↔ x ∈ hereditary θ := by
  change x ∈ (V θ.ord).sep _ ↔ _
  rw [ZFSet.mem_sep]
  exact ⟨And.right,fun h => ⟨(mem_V _ _).mpr (hereditary_rank reg h),h⟩⟩

theorem hereditarySet_transitive {θ : Cardinal.{u}} (reg : θ.IsRegular) : (hereditarySet θ).IsTransitive := by
  intro x hx y hy
  obtain ⟨t,ht,hxt,sz⟩ := (mem_hereditarySet reg).mp hx
  exact (mem_hereditarySet reg).mpr ⟨t,ht,ht.mem_trans hy hxt,sz⟩

end
end Cotorsion.Colorings
