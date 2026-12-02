import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Finset.Lattice.Fold

namespace Cotorsion.FreeAbelianLimit
open CategoryTheory Opposite
universe u v
variable {I : Type u} [SemilatticeSup I] [OrderBot I] (F : Iᵒᵖ ⥤ Type v)

abbrev restriction {i j : I} (h : i ≤ j) : F.obj (op j) → F.obj (op i) :=
  F.map (homOfLE h).op

abbrev evaluation (i : I) (x : F.sections) : F.obj (op i) := x.1 (op i)

/-- Some coordinate separates any given finite set of coherent families. -/
theorem exists_injOn_evaluation (s : Finset F.sections) :
    ∃ i : I, Set.InjOn (evaluation F i) (s : Set F.sections) := by
  classical
  have sep (x y : F.sections) (h : x ≠ y) : ∃ i : I, evaluation F i x ≠ evaluation F i y := by
    by_contra! h'
    apply h
    exact Subtype.ext (funext fun i => h' i.unop)
  let k (xy : F.sections × F.sections) : I :=
    if h : xy.1 ≠ xy.2 then (sep _ _ h).choose else ⊥
  let i := (s ×ˢ s).sup k
  refine ⟨i, ?_⟩
  intro x hx y hy eq
  by_contra h
  have hki : k (x,y) ≤ i := Finset.le_sup (f := k) (Finset.mem_product.mpr ⟨hx,hy⟩)
  have hk : evaluation F (k (x,y)) x = evaluation F (k (x,y)) y :=
    (x.2 (homOfLE hki).op).symm.trans ((congrArg (restriction F hki) eq).trans (y.2 _))
  apply (sep x y h).choose_spec
  have hk' : k (x,y) = (sep x y h).choose := dif_pos h
  rw [hk'] at hk
  exact hk

/-- Injectivity in Lemma 3.13 of Przeździecki. -/
theorem mapDomain_evaluation_injective :
    Function.Injective (fun z : F.sections →₀ ℤ => fun i => z.mapDomain (evaluation F i)) := by
  classical
  intro x y h
  let z := x - y
  suffices z = 0 from sub_eq_zero.mp this
  obtain ⟨i,hi⟩ := exists_injOn_evaluation F z.support
  have hz : z.mapDomain (evaluation F i) = 0 := by
    change (Finsupp.mapDomain.addMonoidHom (evaluation F i)) (x-y) = 0
    rw [map_sub, sub_eq_zero]
    exact congrFun h i
  ext a
  by_cases ha : a ∈ z.support
  · have eq := Finsupp.mapDomain_apply' (z.support : Set F.sections) z (fun _ h => h) hi ha
    rw [hz] at eq
    exact eq.symm
  · exact Finsupp.not_mem_support_iff.mp ha

omit [OrderBot I] in
@[simp]
theorem restriction_restriction {i j k : I} (h : i ≤ j) (h' : j ≤ k) (x : F.obj (op k)) :
    restriction F h (restriction F h' x) = restriction F (h.trans h') x :=
  congrFun (F.map_comp (homOfLE h').op (homOfLE h).op).symm x

omit [OrderBot I] in
@[simp]
theorem restriction_self (i : I) (x : F.obj (op i)) : restriction F (le_refl i) x = x :=
  congrFun (F.map_id (op i)) x

variable (z : (i : I) → F.obj (op i) →₀ ℤ)
variable (hz : ∀ {i j : I} (h : i ≤ j), (z j).mapDomain (restriction F h) = z i)

include hz
omit [OrderBot I] in
theorem supportCard_mono : Monotone (fun i => (z i).support.card) := by
  classical
  intro i j h
  calc (z i).support.card = ((z j).mapDomain (restriction F h)).support.card := by rw [hz h]
       _ ≤ ((z j).support.image (restriction F h)).card :=
          Finset.card_le_card Finsupp.mapDomain_support
       _ ≤ _ := Finset.card_image_le

/-- Countable directedness bounds the finite supports simultaneously. -/
theorem exists_max_support (hω : ∀ g : ℕ → I, ∃ i, ∀ n, g n ≤ i) :
    ∃ b : I, ∀ i : I, (z i).support.card ≤ (z b).support.card := by
  classical
  let f := fun i => (z i).support.card
  have hm : Monotone f := supportCard_mono F z hz
  have hb : ∃ n : ℕ, ∀ i, f i ≤ n := by
    by_contra! h
    choose g hg using h
    obtain ⟨i,hi⟩ := hω g
    exact (not_lt_of_ge (hm (hi (f i)))) (hg (f i))
  have hbound : BddAbove (Set.range f) := by
    obtain ⟨n,hn⟩ := hb
    exact ⟨n,fun _ ⟨i,hi⟩ => hi ▸ hn i⟩
  obtain ⟨b,hb⟩ := Nat.sSup_mem (Set.range_nonempty f) hbound
  refine ⟨b,fun i => ?_⟩
  change f i ≤ f b
  rw [hb]
  exact le_csSup hbound (Set.mem_range_self i)

omit [OrderBot I] in
theorem bijOn_support {i j : I} (h : i ≤ j) (hc : (z j).support.card ≤ (z i).support.card) :
    Set.BijOn (restriction F h) (z j).support (z i).support := by
  classical
  have hs : (z i).support ⊆ (z j).support.image (restriction F h) := by
    rw [← hz h]; exact Finsupp.mapDomain_support
  have eq : (z j).support.image (restriction F h) = (z i).support :=
    (Finset.eq_of_subset_of_card_le hs (Finset.card_image_le.trans hc)).symm
  refine ⟨?_,Finset.card_image_iff.mp (by rw [eq]; exact le_antisymm (supportCard_mono F z hz h) hc),?_⟩
  · intro x hx
    rw [← eq]
    exact Finset.mem_image_of_mem _ hx
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (eq.symm ▸ hy)
    exact ⟨x,hx,rfl⟩

/-- Surjectivity in Lemma 3.13 of Przeździecki for countably directed
semilattices, including the countable subgraphs of a directed graph. -/
theorem existsUnique_mapDomain_evaluation (hω : ∀ g : ℕ → I, ∃ i, ∀ n, g n ≤ i) :
    ∃! x : F.sections →₀ ℤ, ∀ i, x.mapDomain (evaluation F i) = z i := by
  classical
  obtain ⟨b,hb⟩ := exists_max_support F z hz hω
  have bij {i j : I} (hi : b ≤ i) (hij : i ≤ j) :=
    bijOn_support F z hz hij ((hb j).trans (supportCard_mono F z hz hi))
  let e {i : I} (hi : b ≤ i) : (z i).support ≃ (z b).support :=
    Set.BijOn.equiv _ (bij le_rfl hi)
  have ev {i : I} (hi : b ≤ i) (x : (z b).support) :
      restriction F hi ((e hi).symm x) = x := congrArg Subtype.val ((e hi).apply_symm_apply x)
  have compat {i j : I} (hi : b ≤ i) (hij : i ≤ j) (x : (z b).support) :
      restriction F hij ((e (hi.trans hij)).symm x) = ((e hi).symm x : F.obj (op i)) := by
    apply (bij le_rfl hi).injOn ((bij hi hij).mapsTo ((e (hi.trans hij)).symm x).2) ((e hi).symm x).2
    rw [restriction_restriction, ev, ev]
  let branch (x : (z b).support) : F.sections := ⟨fun i =>
      restriction F (le_sup_right : i.unop ≤ b ⊔ i.unop) (((e (i := b ⊔ i.unop) le_sup_left).symm x : (z (b ⊔ i.unop)).support) : F.obj (op (b ⊔ i.unop))), by
    intro j i f
    have h : i.unop ≤ j.unop := le_of_op_hom f
    have he : f = (homOfLE h).op := Subsingleton.elim _ _
    rw [he]
    change restriction F h (restriction F (le_sup_right : j.unop ≤ b ⊔ j.unop)
      (((e (i := b ⊔ j.unop) le_sup_left).symm x : (z (b ⊔ j.unop)).support) : F.obj (op _))) =
      restriction F (le_sup_right : i.unop ≤ b ⊔ i.unop)
        (((e (i := b ⊔ i.unop) le_sup_left).symm x : (z (b ⊔ i.unop)).support) : F.obj (op _))
    rw [← compat (i := b ⊔ i.unop) (j := b ⊔ j.unop) le_sup_left (sup_le_sup_left h b) x,
      restriction_restriction, restriction_restriction]⟩
  have eval {i : I} (hi : b ≤ i) (x : (z b).support) :
      evaluation F i (branch x) = ((e hi).symm x : F.obj (op i)) :=
    compat hi le_sup_right x
  let v : F.sections →₀ ℤ := ∑ x : (z b).support, Finsupp.single (branch x) (z b x)
  have above {i : I} (hi : b ≤ i) : v.mapDomain (evaluation F i) = z i := by
    simp only [v, Finsupp.mapDomain_finset_sum, Finsupp.mapDomain_single, eval hi]
    calc (∑ x : (z b).support, Finsupp.single (((e hi).symm x : (z i).support) : F.obj (op i)) (z b x)) =
          ∑ y : (z i).support, Finsupp.single (y : F.obj (op i)) (z b (e hi y)) := by
            simpa using ((e hi).sum_comp (fun x => Finsupp.single
              (((e hi).symm x : (z i).support) : F.obj (op i)) (z b x))).symm
         _ = ∑ y : (z i).support, Finsupp.single (y : F.obj (op i)) (z i y) := by
            apply Finset.sum_congr rfl
            intro y _
            congr 1
            change z b (restriction F hi y) = z i y
            rw [← hz hi]
            exact Finsupp.mapDomain_apply' _ _ (fun _ h => h) (bij le_rfl hi).injOn y.2
         _ = z i := by
            simpa only [Finsupp.sum, ← Finset.sum_attach (z i).support] using (z i).sum_single
  have hv (i : I) : v.mapDomain (evaluation F i) = z i := by
    let j := b ⊔ i
    have hi : i ≤ j := le_sup_right
    rw [← hz hi, ← above (i := j) le_sup_left, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr (fun x _ => (x.2 (homOfLE hi).op).symm)
  exact ⟨v,hv,fun x hx => mapDomain_evaluation_injective F (funext fun i => (hx i).trans (hv i).symm)⟩

end Cotorsion.FreeAbelianLimit
