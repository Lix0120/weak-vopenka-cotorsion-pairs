import WvpCpc.Colorings.Guessing
import WvpCpc.Tower.Members
import Mathlib.SetTheory.Cardinal.Cofinality

namespace Cotorsion.Colorings
open Cardinal Set InverseSystem.Material Wilson
universe u
noncomputable section

def hereditary (θ : Cardinal.{u}) : Set ZFSet.{u} :=
  {x | ∃ t : ZFSet.{u}, t.IsTransitive ∧ x ∈ t ∧ #(Members t) < θ}

def small (μ : Cardinal.{u}) (s : Set ZFSet.{u}) :=
  ∃ (I : Type u) (f : I → ZFSet.{u}), #I < μ ∧ range f = s

/-- The stationary guessing-model characterization of ISP, with internal unboundedness as in
Krueger, Corollary 1.5. The values of the club functions have size less than μ. -/
def ISP (μ : Cardinal.{u}) :=
  ∀ (θ : Cardinal.{u}), θ.IsRegular → μ ≤ θ → ∀ p ∈ hereditary θ,
    ∀ F : List ZFSet.{u} → Set ZFSet.{u},
      (∀ l, (∀ x ∈ l, x ∈ hereditary θ) → small μ (F l) ∧ F l ⊆ hereditary θ) →
      ∃ N : Set ZFSet.{u}, small μ N ∧ N ⊆ hereditary θ ∧ p ∈ N ∧
        (∀ l, (∀ x ∈ l, x ∈ N) → F l ⊆ N) ∧
        (∀ a ⊆ N, a.Countable → (∃ b ∈ N, a ⊆ ZFSet.toSet b) →
          ∃ b ∈ N, b.toSet.Countable ∧ a ⊆ b.toSet) ∧
        (∀ a ⊆ N, (∃ b ∈ N, a ⊆ ZFSet.toSet b) →
          (∀ b ∈ N, b.toSet.Countable → b.sep (· ∈ a) ∈ N) →
          ∃ h ∈ N, h.toSet ∩ N = a)

variable {D : Type u}

def code (a : Set D) := ZFSet.range (fun i : a => element i.val)
def decode (z : ZFSet.{u}) := {x : D | element x ∈ z}

private theorem mem_code {z : ZFSet.{u}} {a : Set D} : z ∈ code a ↔ z ∈ element '' a := by
  rw [code,ZFSet.mem_range]
  exact ⟨fun ⟨i,hi⟩ => ⟨i.val,i.prop,hi⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩

theorem decode_code (a : Set D) : decode (code a) = a := by
  ext x
  change element x ∈ code a ↔ _
  rw [mem_code]
  exact element_injective.mem_set_image

private theorem ambient {μ : Cardinal.{u}} (hm : ℵ₀ ≤ μ) :
    ∃ θ : Cardinal.{u}, θ.IsRegular ∧ μ ≤ θ ∧
      (∀ d : D, element d ∈ hereditary θ) ∧ (∀ a : Set D, code a ∈ hereditary θ) := by
  let t := ZFSet.range (Sum.elim (@element D) (@code D))
  let T := Wilson.V t.rank
  let k := max μ #(Members T)
  let θ := Order.succ k
  have h (x : ZFSet.{u}) (hx : x ∈ t) : x ∈ hereditary θ :=
    ⟨T,V_transitive _,(mem_V _ _).mpr (ZFSet.rank_lt_of_mem hx),(le_max_right _ _).trans_lt (Order.lt_succ k)⟩
  refine ⟨θ,isRegular_succ (hm.trans (le_max_left _ _)),(le_max_left _ _).trans (Order.le_succ _),?_,?_⟩
  · intro d
    exact h _ (ZFSet.mem_range.mpr ⟨Sum.inl d,rfl⟩)
  · intro a
    exact h _ (ZFSet.mem_range.mpr ⟨Sum.inr a,rfl⟩)

private theorem countable_small {μ : Cardinal.{u}} (hm : ℵ₀ < μ) (s : Set ZFSet.{u}) (hs : s.Countable) : small μ s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|h
  · exact ⟨PEmpty.{u+1},fun i => i.elim,by simpa using (aleph0_pos.trans hm),by ext z; exact ⟨fun ⟨i,_⟩ => i.elim,False.elim⟩⟩
  obtain ⟨f,hf⟩ := hs.exists_eq_range h
  refine ⟨ULift.{u} ℕ,fun k => f k.down,by simpa using hm,?_⟩
  rw [hf]
  exact Set.ext fun _ => ⟨fun ⟨k,h'⟩ => ⟨k.down,h'⟩,fun ⟨k,h'⟩ => ⟨⟨k⟩,h'⟩⟩

private theorem small_union {μ : Cardinal.{u}} (hm : ℵ₀ ≤ μ) {a b : Set ZFSet.{u}} (ha : small μ a) (hb : small μ b) :
    small μ (a ∪ b) := by
  obtain ⟨I,f,hI,rfl⟩ := ha
  obtain ⟨J,g,hJ,rfl⟩ := hb
  refine ⟨I ⊕ J,Sum.elim f g,by simpa using add_lt_of_lt hm hI hJ,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl (mem_range_self i)
    | inr j => exact Or.inr (mem_range_self j)
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr j,rfl⟩

/-- Restriction of the material guessing model to D and its powerset. -/
theorem model_of_isp_club {I : Type} [Countable I] {μ : Cardinal.{u}} (hm : ℵ₀ < μ) (isp : ISP μ)
    (f : I → ZFSet.{u} → ZFSet.{u} → D ⊕ Set D)
    (K : List ZFSet.{u} → Set (D ⊕ Set D)) (hK : ∀ l, #(K l) < μ) :
    ∃ (N : Guessing D) (M : Set ZFSet.{u}), #N.points < μ ∧
      (∀ x, x ∈ N.points ↔ element x ∈ M) ∧ (∀ a, a ∈ N.sets ↔ code a ∈ M) ∧
      code (Set.univ : Set D) ∈ M ∧
      (∀ n, ∀ x ∈ M, ∀ y ∈ M, Sum.elim (@element D) (@code D) (f n x y) ∈ M) ∧
      (∀ l, (∀ x ∈ l, x ∈ M) → ∀ z ∈ K l, Sum.elim (@element D) (@code D) z ∈ M) ∧ small μ M := by
  classical
  obtain ⟨θ,reg,leθ,pt,st⟩ := ambient (D := D) hm.le
  let W (x y : ZFSet.{u}) := {code (decode (D := D) x)} ∪ (if (decode (D := D) x).Countable then element '' (decode x : Set D) else ∅) ∪
    range (fun n => Sum.elim (@element D) (@code D) (f n x y))
  let F (l : List ZFSet.{u}) := match l with | x :: y :: _ => W x y | _ => ∅
  have hw (x y) : (W x y).Countable := by
    unfold W
    refine (countable_singleton _ |>.union ?_).union (countable_range _)
    split_ifs with h
    · exact h.image _
    · exact countable_empty
  have hW (x y) : W x y ⊆ hereditary θ := by
    rintro v ((h|h)|⟨n,rfl⟩)
    · obtain rfl := mem_singleton_iff.mp h
      exact st _
    · split_ifs at h
      · obtain ⟨d,_,rfl⟩ := h
        exact pt _
      · exact h.elim
    · change Sum.elim (@element D) (@code D) (f n x y) ∈ hereditary θ
      cases f n x y with
      | inl d => exact pt d
      | inr a => exact st a
  have hF (l) : small μ (F l) ∧ F l ⊆ hereditary θ := by
    cases l with
    | nil => exact ⟨countable_small hm _ countable_empty,empty_subset _⟩
    | cons x l =>
      cases l with
      | nil => exact ⟨countable_small hm _ countable_empty,empty_subset _⟩
      | cons y l => exact ⟨countable_small hm _ (hw x y),hW x y⟩
  let enc := Sum.elim (@element D) (@code D)
  have eh (z) : enc z ∈ hereditary θ := by cases z with | inl x => exact pt x | inr a => exact st a
  obtain ⟨M,hM,_,hu,closed,internal,guess⟩ := isp θ reg leθ (code (Set.univ : Set D)) (st _)
    (fun l => F l ∪ enc '' K l) (fun l _ => ⟨small_union hm.le (hF l).1
      ⟨K l,fun z => enc z.val,hK l,by ext x; exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.prop,h⟩,fun ⟨z,hz,h⟩ => ⟨⟨z,hz⟩,h⟩⟩⟩,
      union_subset (hF l).2 (by rintro _ ⟨z,_,rfl⟩; exact eh z)⟩)
  have closed' (x y) (hx : x ∈ M) (hy : y ∈ M) : W x y ⊆ M := fun _ h =>
    closed [x,y] (by simpa using And.intro hx hy) (Or.inl h)
  have inter {b : ZFSet.{u}} (hb : b ∈ M) : code (decode (D := D) b) ∈ M := closed' b b hb hb (Or.inl (Or.inl rfl))
  let E : Set D := element ⁻¹' M
  let B : Set (Set D) := code ⁻¹' M
  have count_dec {b : ZFSet.{u}} (hb : b.toSet.Countable) : (decode (D := D) b).Countable := hb.preimage element_injective
  have eD : ∀ a : Set D, element '' a ⊆ (code (Set.univ : Set D)).toSet := by
    rintro _ _ ⟨x,_,rfl⟩
    exact mem_code.mpr ⟨x,mem_univ _,rfl⟩
  let N : Guessing D := {
    points := E
    sets := B
    internal := by
      intro a ha hcount
      obtain ⟨b,hb,hbc,hab⟩ := internal (element '' a) (image_subset_iff.mpr ha) (hcount.image _) ⟨_,hu,eD a⟩
      exact ⟨decode b,inter hb,count_dec hbc,fun x hx => hab ⟨x,hx,rfl⟩⟩
    countable_subset := by
      intro a ha hc x hx
      have hdec := decode_code a
      apply closed' (code a) (code a) ha ha
      refine Or.inl (Or.inr ?_)
      rw [hdec,if_pos hc]
      exact ⟨x,hx,rfl⟩
    guess := by
      intro a ha htrace
      obtain ⟨z,hz,he⟩ := guess (element '' a) (image_subset_iff.mpr ha) ⟨_,hu,eD a⟩ (fun b hb hbc => by
        have htr := htrace (decode b) (inter hb) (count_dec hbc)
        have eq : b.sep (· ∈ element '' a) = code (a ∩ decode b) := by
          ext v
          simp only [ZFSet.mem_sep,mem_code]
          exact ⟨fun ⟨hv,x,hx,he⟩ => ⟨x,⟨hx,(show element x ∈ b by rw [he]; exact hv)⟩,he⟩, fun ⟨x,hx,he⟩ => ⟨he ▸ hx.2,⟨x,hx.1,he⟩⟩⟩
        exact eq ▸ htr)
      refine ⟨decode z,inter hz,?_⟩
      ext x
      change (element x ∈ z.toSet ∩ M) ↔ x ∈ a
      rw [he]
      exact element_injective.mem_set_image }
  obtain ⟨I,g,hI,hr⟩ := hM
  have emb : Nonempty (N.points ↪ I) := by
    have ex (x : N.points) : ∃ i, g i = element x.val := by
      change element x.val ∈ range g
      rw [hr]
      exact x.prop
    choose k hk using ex
    exact ⟨⟨k,fun x y h => Subtype.ext (element_injective ((hk x).symm.trans ((congrArg g h).trans (hk y))))⟩⟩
  exact ⟨N,M,(show #N.points ≤ #I from emb).trans_lt hI,fun _ => Iff.rfl,fun _ => Iff.rfl,hu,
    (fun n x hx y hy => closed' x y hx hy (Or.inr (mem_range_self n))),
    (fun l hl z hz => closed l hl (Or.inr ⟨z,hz,rfl⟩)),I,g,hI,hr⟩

/-- Restriction of the material guessing model to D and its powerset. -/
theorem model_of_isp {I : Type} [Countable I] {μ : Cardinal.{u}} (hm : ℵ₀ < μ) (isp : ISP μ)
    (f : I → ZFSet.{u} → ZFSet.{u} → D ⊕ Set D) :
    ∃ (N : Guessing D) (M : Set ZFSet.{u}), #N.points < μ ∧
      (∀ x, x ∈ N.points ↔ element x ∈ M) ∧ (∀ a, a ∈ N.sets ↔ code a ∈ M) ∧
      code (Set.univ : Set D) ∈ M ∧
      ∀ n, ∀ x ∈ M, ∀ y ∈ M, Sum.elim (@element D) (@code D) (f n x y) ∈ M := by
  obtain ⟨N,M,hp,he,hs,hu,hf,_⟩ := model_of_isp_club hm isp f (fun _ => ∅)
    (fun _ => by simpa using (aleph0_pos.trans hm))
  exact ⟨N,M,hp,he,hs,hu,hf⟩

end
end Cotorsion.Colorings
