import WvpCpc.Colorings.BooleanPos
import WvpCpc.Colorings.BooleanNames

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u
variable {B D I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

theorem Element.domain_card (f : Element B D) (cc : ChainCondition κ (Pos B)) :
    #({x : D | f.val x ≠ ⊥} : Set D) ≤ κ := by
  let g (x : {d // f.val d ≠ ⊥}) : Pos B := ⟨f.val x.val,x.prop⟩
  have inc {x y : {d // f.val d ≠ ⊥}} (h : x ≠ y) : Incompatible (g x) (g y) := by
    rintro ⟨z,hx,hy⟩
    exact z.prop (bot_unique ((le_inf (show z.val ≤ f.val x.val from hx) hy).trans
      (disjoint_iff.mp (f.disjoint (fun eq => h (Subtype.ext eq)))).le))
  have inj : Function.Injective g := fun x y h => Classical.byContradiction fun hh => inc hh ⟨g x,le_rfl,h.le⟩
  change #{d // f.val d ≠ ⊥} ≤ κ
  rw [← Cardinal.mk_range_eq g inj]
  apply cc
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  exact inc (fun eq => h (congrArg g eq))

theorem ground_bound [Preorder D] (cc : ChainCondition κ (Pos B)) (hk : ℵ₀ ≤ κ)
    (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) (hI : #I ≤ κ)
    (d : B) (S : D → B) (enum : ∃ f : I → Element B D, ∀ x, d ⊓ S x ≤ ⨆ i, (f i).val x) :
    ∃ E, ∀ x, d ⊓ S x ≠ ⊥ → x ≤ E := by
  obtain ⟨f,hf⟩ := enum
  let T (i : I) := {x | (f i).val x ≠ ⊥}
  have h := mk_iUnion_le_lift T
  simp only [lift_id] at h
  obtain ⟨E,hE⟩ := upper (⋃ i, T i) (h.trans ((mul_le_mul' hI (ciSup_le' fun i => (f i).domain_card cc)).trans_eq (mul_eq_self hk)))
  refine ⟨E,fun x hx => hE (mem_iUnion.mpr ?_)⟩
  obtain ⟨i,hi⟩ := dense_iSup (fun i => (f i).val x) (hf x) hx
  exact ⟨i,fun eq => hi (by rw [eq,inf_bot_eq])⟩

theorem ground_bound_countable [Preorder D] (cc : ChainCondition κ (Pos B)) (hk : ℵ₀ ≤ κ)
    (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) (d : B) (S : D → B) (hc : CountableAt d S) :
    ∃ E, ∀ x, d ⊓ S x ≠ ⊥ → x ≤ E := by
  obtain ⟨f,hf⟩ := hc
  apply ground_bound (I := ULift.{u} ℕ) cc hk upper (by simpa using hk) d S
  exact ⟨fun i => f i.down,fun x => (hf x).trans (iSup_le fun n => le_iSup (fun i : ULift.{u} ℕ => (f i.down).val x) ⟨n⟩)⟩

theorem descend_name [SemilatticeSup D] (c : Coloring D) (cc : ChainCondition κ (Pos B × Pos B))
    (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) {b : B} (hb : b ≠ ⊥) (H : D → B) (n : ℕ)
    (cof : ∀ x : D, b ≤ ⨆ y : Ici x, H y.val)
    (bounded : ∀ x y : D, x ≤ y → n < c.c x y → b ⊓ H x ⊓ H y = ⊥) :
    ∃ A : Set D, IsCofinal A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≤ y → c.c x y ≤ n := by
  let p : Pos B := ⟨b,hb⟩
  let U (r : Iic p) (x : D) := r.val.val ≤ H x
  have mono {r s : Iic p} {x : D} (h : s ≤ r) (hx : U r x) : U s x := (show s.val.val ≤ r.val.val from h).trans hx
  apply c.descent n U mono _ _ (cc.below_square p) upper ⟨p,Set.mem_Iic.mpr (le_refl p)⟩
  · intro r x
    obtain ⟨y,hy⟩ := dense_iSup _ ((show r.val.val ≤ b from r.prop).trans (cof x)) r.val.prop
    let s : Pos B := ⟨r.val.val ⊓ H y.val,hy⟩
    have hs : s ≤ r.val := (show s.val ≤ r.val.val from inf_le_left)
    exact ⟨⟨s,hs.trans r.prop⟩,hs,y.val,y.prop,inf_le_right⟩
  · intro r x y hx hy le
    apply le_of_not_gt
    intro hbad
    exact r.val.prop (bot_unique ((le_inf (le_inf (show r.val.val ≤ b from r.prop) hx) hy).trans (bounded x y le hbad).le))

end Cotorsion.Colorings.BooleanNames
