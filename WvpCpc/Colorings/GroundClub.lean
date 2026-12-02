import WvpCpc.Colorings.GroundGuessing

namespace Cotorsion.Colorings
open Set Cardinal BooleanNames
universe u
variable {D : Type u}

/-- A two-sorted guessing model in the ground model from ISP over the two-element Boolean algebra. -/
theorem powerModel_of_ISPAt {μ : Cardinal.{u}} (isp : ISPAt (⊤ : Prop) μ.ord) (d : D)
    (C : List (Tag Prop D) → Set (Tag Prop D)) (size : ∀ l, #(C l) < μ) :
    ∃ N : Guessing D, d ∈ N.points ∧ #N.members < μ ∧ ∀ l, (∀ v ∈ l, v ∈ N.members) → C l ⊆ N.members := by
  let U := (univ : Set D)
  let cl : ClubName μ.ord (⊤ : Prop) U := {
    val := C
    congr := by
      intro q l l' z z' _ hl hz
      by_cases hq : q
      · have eq : q = ⊤ := propext ⟨fun _ => trivial,fun _ => hq⟩
        rw [eq] at hl hz ⊢
        have e : l = l' := by simpa only [List.forall₂_eq_eq_eq] using (hl.imp (fun _ _ h => equalTag_top_iff.mp h))
        rw [e,equalTag_top_iff.mp hz]
      · exact propext ⟨fun h => (hq h.1).elim,fun h => (hq h.1).elim⟩
    carrier := by
      intro q _ l _ z _
      cases z with | inl _ => exact fun _ => trivial | inr _ => exact fun _ _ => trivial
    small := by
      intro q _ hn l _
      obtain rfl := top_of_pos hn
      exact ⟨⊤,le_rfl,true_ne_bot,smallAt_top_iff.mpr (size l)⟩ }
  obtain ⟨p,_,pn,M,_,sz,clo⟩ := isp D U Empty (fun i => i.elim) cl d ⊤ le_rfl le_top true_ne_bot
  obtain rfl := top_of_pos pn
  let N : Guessing D := {
    points := M.E
    sets := M.M
    countable_subset := fun b hb hc => subsetAt_top_iff.mp (M.countable_subset le_rfl (fun _ => hb) (countableAt_top_iff.mpr hc))
    internal := by
      intro a ha hc
      obtain ⟨r,_,rn,t,ht,hc,sub⟩ := M.internal le_rfl true_ne_bot (subsetAt_top_iff.mpr ha) (countableAt_top_iff.mpr hc)
      obtain rfl := top_of_pos rn
      exact ⟨t,ht trivial,countableAt_top_iff.mp hc,subsetAt_top_iff.mp sub⟩
    guess := by
      intro a ha trace
      obtain ⟨r,_,rn,t,ht,eq⟩ := M.guess le_rfl true_ne_bot (subsetAt_top_iff.mpr ha) (fun r _ rn b hb hc => by
        obtain rfl := top_of_pos rn
        exact ⟨⊤,le_rfl,true_ne_bot,fun _ => trace b (hb trivial) (countableAt_top_iff.mp hc)⟩)
      obtain rfl := top_of_pos rn
      exact ⟨t,ht trivial,eqAt_top_iff.mp eq⟩ }
  exact ⟨N,M.param trivial,smallAt_top_iff.mp sz,fun l hl z hz =>
    clo ⊤ le_rfl l (fun v hv _ => hl v hv) z (fun _ => hz) trivial⟩

end Cotorsion.Colorings
