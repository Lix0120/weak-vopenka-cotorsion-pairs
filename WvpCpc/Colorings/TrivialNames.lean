import WvpCpc.Colorings.StationaryGuessing

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u v
variable {D : Type u}

theorem true_of_pos {q : Prop} (h : q ≠ ⊥) : q := by
  by_contra hn
  exact h (propext ⟨hn,False.elim⟩)

theorem top_of_pos {q : Prop} (h : q ≠ ⊥) : q = ⊤ := propext ⟨fun _ => trivial,fun _ => true_of_pos h⟩

theorem true_ne_bot : (⊤ : Prop) ≠ ⊥ := fun e => (show (True : Prop) = False from e).mp trivial

theorem subsetAt_top_iff {S T : Set D} : SubsetAt (⊤ : Prop) S T ↔ S ⊆ T :=
  ⟨fun h x hx => h x ⟨trivial,hx⟩,fun h _ hx => h hx.2⟩

theorem eqAt_top_iff {S T : Set D} : EqAt (⊤ : Prop) S T ↔ S = T :=
  ⟨fun h => Subset.antisymm (subsetAt_top_iff.mp h.1) (subsetAt_top_iff.mp h.2),
    fun h => h ▸ eqAt_refl _ _⟩

theorem equalTag_top_iff {s t : Tag Prop D} : EqualTag (⊤ : Prop) s t ↔ s = t := by
  cases s with
  | inl x => cases t <;> simp [EqualTag,true_ne_bot]
  | inr s =>
    cases t with
    | inl x => simp [EqualTag,true_ne_bot]
    | inr t => exact ⟨fun h => congrArg Sum.inr (eqAt_top_iff.mp h),fun h => eqAt_top_iff.mpr (Sum.inr.inj h)⟩

private theorem emb_of_cover {I : Type v} (s : Set D) (f : I → Element Prop D)
    (h : ∀ x ∈ s, ∃ i, (f i).val x) : Nonempty (s ↪ I) := by
  classical
  choose k hk using fun x : s => h x.val x.prop
  refine ⟨⟨k,fun x y he => ?_⟩⟩
  by_contra hn
  have hh := (f (k y)).disjoint (fun he => hn (Subtype.ext he))
  exact (disjoint_iff_inf_le.mp hh) ⟨he ▸ hk x,hk y⟩

private def enumOfEmb {I : Type v} {s : Set D} (e : s ↪ I) (i : I) : Element Prop D where
  val x := ∃ h : x ∈ s, e ⟨x,h⟩ = i
  disjoint _ _ h :=  disjoint_iff_inf_le.mpr (fun ⟨⟨_,ex⟩,⟨_,ey⟩⟩ =>
    h (congrArg Subtype.val (e.injective (ex.trans ey.symm))))

theorem countableAt_top_iff {s : Set D} : CountableAt (⊤ : Prop) s ↔ s.Countable := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨e⟩ := emb_of_cover s f (fun x hx => by simpa only [iSup_Prop_eq] using h x ⟨trivial,hx⟩)
    exact Set.countable_iff_exists_injective.mpr ⟨_,e.injective⟩
  · intro h
    obtain ⟨k,hk⟩ := Set.countable_iff_exists_injective.mp h
    refine ⟨enumOfEmb ⟨k,hk⟩,fun x hx => ?_⟩
    rw [iSup_Prop_eq]
    exact ⟨k ⟨x,hx.2⟩,hx.2,rfl⟩

theorem smallAt_top_iff {μ : Cardinal.{u}} {s : Set (Tag Prop D)} :
    SmallAt (⊤ : Prop) μ.ord s ↔ #s < μ := by
  classical
  constructor
  · rintro ⟨α,ha,f,h⟩
    obtain ⟨e⟩ := emb_of_cover s f (fun x hx => by
      obtain ⟨r,_,hn,i,y,hy,he⟩ := h ⊤ le_rfl true_ne_bot x (fun _ => hx)
      rw [top_of_pos hn] at hy he
      exact ⟨i,(equalTag_top_iff.mp he).symm ▸ hy trivial⟩)
    exact (mk_le_of_injective e.injective).trans_lt (by simpa using Cardinal.lt_ord.mp ha)
  · intro h
    let α := (#s).ord
    have le : #s ≤ #α.toType := by simp [α]
    obtain ⟨e⟩ : Nonempty (s ↪ α.toType) := le
    refine ⟨α,ord_lt_ord.mpr h,enumOfEmb e,fun q _ hn x hx => ?_⟩
    have hx' := hx (true_of_pos hn)
    refine ⟨q,le_rfl,hn,e ⟨x,hx'⟩,x,fun _ => ⟨hx',rfl⟩,?_⟩
    rw [top_of_pos hn]
    exact equalTag_top_iff.mpr rfl

end Cotorsion.Colorings.BooleanNames
