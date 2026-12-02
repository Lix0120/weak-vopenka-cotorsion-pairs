import WvpCpc.Colorings.GroundGuessing

namespace Cotorsion.Colorings
open Set Cardinal BooleanNames
universe u
noncomputable section

/-- The material stationary guessing-model principle on H(θ) implies the
stationary guessing-model principle on each set and its powerset. -/
theorem ISP.to_ISPAt {μ : Cardinal.{u}} (isp : ISP μ) (hm : ℵ₀ < μ) (reg : μ.IsRegular) :
    ISPAt (⊤ : Prop) μ.ord := by
  classical
  intro D U I hI Q C d t _ hd hn
  obtain rfl := top_of_pos hn
  let R (i : I) := (Q i).onCarrier U
  let good (i : I) (a : Set D) (e : D) (w : D × D × Set D) := (R i).holds ⊤ a e w.1 w.2.1 w.2.2
  let witness i a e := if h : ∃ w, good i a e w then h.choose else (d,d,∅)
  let W (i : I) (a : Set D) (e : D) : Set (Tag Prop D) :=
    {.inl (witness i a e).1,.inl (witness i a e).2.1,.inr (witness i a e).2.2}
  let A : List (Tag Prop D) → Set (Tag Prop D)
    | [.inr a,.inl e] => ⋃ i, W i a e
    | [.inr a] => {.inr (a ∩ U : Set D)}
    | _ => ∅
  have ac (l) : (A l).Countable := by
    unfold A
    split
    · apply Set.countable_iUnion
      exact fun i => (finite_singleton _ |>.insert _ |>.insert _).countable
    · exact countable_singleton _
    · exact countable_empty
  let ok (l : List (Tag Prop D)) := ∀ v ∈ l, InCarrier U ⊤ v
  let K (l : List (Tag Prop D)) : Set (Tag Prop D) := {(.inl d)} ∪ A l ∪ (if ok l then C.val l else ∅)
  have hK (l) : #(K l) < μ := by
    apply (mk_union_le _ _).trans_lt
    apply add_lt_of_lt hm.le (((countable_singleton _).union (ac l)).le_aleph0.trans_lt hm)
    split_ifs with h
    · obtain ⟨r,_,rn,sm⟩ := C.small ⊤ le_rfl true_ne_bot l h
      rw [top_of_pos rn] at sm
      exact smallAt_top_iff.mp sm
    · simpa using aleph0_pos.trans hm
  obtain ⟨M,small,closed⟩ := powerModel_of_isp hm reg isp K hK
  have md : d ∈ M.points := closed [] (by simp) (Or.inl (Or.inl rfl) : Sum.inl d ∈ K [])
  have inter (a) (ha : a ∈ M.sets) : a ∩ U ∈ M.sets := by
    apply (closed [Sum.inr a] _ (Or.inl (Or.inr rfl) : Sum.inr (a ∩ U : Set D) ∈ K [.inr a]))
    simpa using ha
  let N := M.restrict U inter
  have nm (z) (hz : z ∈ N.members) : z ∈ M.members := by
    cases z with | inl x => exact hz.1 | inr a => exact hz.1
  have carrier (z) (hz : z ∈ N.members) : InCarrier U ⊤ z := by
    cases z with
    | inl x => exact fun _ => hz.2
    | inr a => exact subsetAt_top_iff.mpr hz.2
  have inN (z) (hz : z ∈ M.members) (hc : InCarrier U ⊤ z) : z ∈ N.members := by
    cases z with
    | inl x => exact ⟨hz,hc trivial⟩
    | inr a => exact ⟨hz,subsetAt_top_iff.mp hc⟩
  have elem (i : I) (a) (ha : a ∈ N.sets) (e) (he : e ∈ N.points) (x y h) (v : (R i).holds ⊤ a e x y h) :
      ∃ x' ∈ N.points, ∃ y' ∈ N.points, ∃ h' ∈ N.sets, (R i).holds ⊤ a e x' y' h' := by
    have ex : ∃ w, good i a e w := ⟨(x,y,h),v⟩
    have hw : good i a e (witness i a e) := by simpa only [witness,dif_pos ex] using ex.choose_spec
    let l : List (Tag Prop D) := [.inr a,.inl e]
    have hl : ∀ t ∈ l, t ∈ M.members := by simpa [l] using And.intro ha.1 he.1
    have member (z) (hz : z ∈ W i a e) : z ∈ M.members :=
      closed l hl (Or.inl (Or.inr (mem_iUnion_of_mem i hz)))
    exact ⟨_,⟨member _ (Or.inl rfl),hw.1 trivial⟩,_,⟨member _ (Or.inr (Or.inl rfl)),hw.2.1 trivial⟩,_,
      ⟨member _ (Or.inr (Or.inr rfl)),subsetAt_top_iff.mp hw.2.2.1⟩,hw⟩
  let B := N.toBoolean d ⟨md,hd trivial⟩ R elem
  refine ⟨⊤,le_rfl,true_ne_bot,B,?_,smallAt_top_iff.mpr ((mk_le_mk_of_subset (fun _ => nm _)).trans_lt small),?_⟩
  · intro q _ z hq
    by_cases h : q
    · obtain rfl := top_of_pos (show q ≠ ⊥ from fun f => f.mp h)
      exact carrier z (hq trivial)
    · have hf : q = ⊥ := propext ⟨h,False.elim⟩
      rw [hf]
      cases z with
      | inl x => exact bot_le
      | inr s => exact fun _ => inf_le_left.trans bot_le
  · intro q _ l hl z hz hq
    obtain rfl := top_of_pos (show q ≠ ⊥ from fun h => h.mp hq)
    have hl' (v) (hv : v ∈ l) : v ∈ N.members := hl v hv trivial
    have hOk : ok l := fun v hv => carrier v (hl' v hv)
    apply inN z (closed l (fun v hv => nm v (hl' v hv)) _)
    · exact C.carrier ⊤ le_rfl l hOk z hz
    · exact Or.inr (by simpa [hOk] using hz trivial)

end
end Cotorsion.Colorings
