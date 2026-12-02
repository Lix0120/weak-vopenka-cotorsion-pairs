import WvpCpc.Colorings.ISPMaterial
import WvpCpc.Colorings.HereditaryClub

namespace Cotorsion.Colorings
open Set Cardinal BooleanNames InverseSystem.Material
universe u

private theorem liftList {D : Type u} (v : D → ZFSet.{u}) (E : Set D) (l : List ZFSet.{u})
    (h : ∀ x ∈ l, x ∈ v '' E) : ∃ t : List D, (∀ x ∈ t, x ∈ E) ∧ t.map v = l := by
  induction l with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x l ih =>
    obtain ⟨z,hz,rfl⟩ := h x (List.mem_cons_self _ _)
    obtain ⟨t,ht,rfl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨z :: t,by simpa using And.intro hz ht,rfl⟩

theorem isp_of_ISPAt {μ : Cardinal.{u}} (hm : ℵ₀ < μ) (isp : ISPAt (⊤ : Prop) μ.ord) : ISP μ := by
  intro θ reg _ d hd F hF
  obtain ⟨d,rfl⟩ := exists_memberVal ((mem_hereditarySet reg).mpr hd)
  obtain ⟨N,dN,sz,pack,cut,clo⟩ := hereditaryModel_of_ISPAt hm reg isp d F hF
  let E := N.points
  let M : Set ZFSet.{u} := HPoint.val '' E
  have smallE : #E < μ := by
    let f : E → N.members := fun x => ⟨Sum.inl x.val,x.prop⟩
    exact (mk_le_of_injective (f := f) (fun a b e => Subtype.ext (Sum.inl.inj (congrArg Subtype.val e)))).trans_lt sz
  have liftSub {a : Set ZFSet.{u}} (ha : a ⊆ M) : HPoint.val ⁻¹' a ⊆ E := fun z hz => by
    obtain ⟨y,hy,eq⟩ := ha hz
    exact HPoint.val.injective eq ▸ hy
  have cutcount (b : HPoint θ) {s : Set (HPoint θ)} (hc : s.Countable) :
      (HPoint.val (HPoint.cut reg s b)).toSet.Countable := by
    rw [← HPoint.image_members reg,HPoint.members_cut]
    exact (hc.mono inter_subset_left).image _
  refine ⟨M,⟨E,fun z => HPoint.val z.val,smallE,?_⟩,?_,⟨d,dN,rfl⟩,?_,?_,?_⟩
  · ext z
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.prop,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  · rintro _ ⟨x,_,rfl⟩
    exact HPoint.in_hereditary reg x
  · intro l hl z hz
    obtain ⟨l,hl',rfl⟩ := liftList _ _ l hl
    obtain ⟨w,rfl⟩ := exists_memberVal ((mem_hereditarySet reg).mpr ((hF _ (fun _ hx => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
      exact HPoint.in_hereditary reg x)).2 hz))
    exact ⟨w,clo l hl' hz,rfl⟩
  · rintro a ha hc ⟨_,⟨b,hb,rfl⟩,hab⟩
    obtain ⟨s,hs,hsc,has⟩ := N.internal (HPoint.val ⁻¹' a) (liftSub ha) (hc.preimage HPoint.val.injective)
    refine ⟨_,⟨HPoint.cut reg s b,cut s hs b hb,rfl⟩,cutcount b hsc,?_⟩
    intro z hz
    obtain ⟨w,_,rfl⟩ := ha hz
    have hw : w ∈ (HPoint.cut reg s b).members := HPoint.members_cut reg s b ▸ (show w ∈ s ∩ HPoint.members b from ⟨has hz,hab hz⟩)
    exact hw
  · rintro a ha ⟨_,⟨b,hb,rfl⟩,hab⟩ trace
    let A : Set (HPoint θ) := HPoint.val ⁻¹' a
    obtain ⟨s,hs,eq⟩ := N.guess A (liftSub ha) (fun t ht hc => by
      let k := HPoint.cut reg t b
      obtain ⟨v,hv,ev⟩ := trace (HPoint.val k) ⟨k,cut t ht b hb,rfl⟩ (cutcount b hc)
      have eq' : HPoint.members v = A ∩ t := by
        ext x
        change HPoint.val x ∈ HPoint.val v ↔ _
        rw [ev,ZFSet.mem_sep]
        change (x ∈ k.members ∧ HPoint.val x ∈ a) ↔ _
        rw [HPoint.members_cut]
        exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,hab h.1⟩,h.1⟩⟩
      exact eq' ▸ pack v hv)
    let k := HPoint.cut reg s b
    refine ⟨_,⟨k,cut s hs b hb,rfl⟩,?_⟩
    ext x
    constructor
    · rintro ⟨hx,⟨z,hz,rfl⟩⟩
      change z ∈ k.members at hx
      rw [HPoint.members_cut] at hx
      exact (show z ∈ A from eq ▸ (show z ∈ s ∩ E from ⟨hx.1,hz⟩))
    · intro hx
      obtain ⟨z,hz,rfl⟩ := ha hx
      refine ⟨?_,z,hz,rfl⟩
      change z ∈ k.members
      rw [HPoint.members_cut]
      exact ⟨(show z ∈ s ∩ E from eq.symm ▸ (show z ∈ A from hx)).1,hab hx⟩

/-- For regular μ > ℵ₀, the material H(θ) formulation and its two-sorted
powerset formulation are equivalent. -/
theorem isp_iff_ISPAt {μ : Cardinal.{u}} (hm : ℵ₀ < μ) (reg : μ.IsRegular) :
    ISP μ ↔ ISPAt (⊤ : Prop) μ.ord := ⟨fun h => h.to_ISPAt hm reg,isp_of_ISPAt hm⟩

end Cotorsion.Colorings
