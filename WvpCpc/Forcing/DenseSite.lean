import WvpCpc.Forcing.Grothendieck
import Mathlib.Order.Heyting.Regular
import Mathlib.Order.UpperLower.Basic
import Mathlib.CategoryTheory.Category.Preorder

namespace Cotorsion.Forcing
open CategoryTheory Opposite
universe u v
noncomputable section
variable {P : Type u} [Preorder P]

abbrev RegularOpen (P : Type u) [Preorder P] := Heyting.Regular (LowerSet P)

instance regularOpenCompleteBoolean : CompleteBooleanAlgebra (RegularOpen P) := by
  letI : CompleteLattice (RegularOpen P) := { Heyting.Regular.gi.liftCompleteLattice with
    toLattice := (inferInstance : Lattice (RegularOpen P)), top := ⊤, bot := ⊥,
    le_top := fun _ => le_top, bot_le := fun _ => bot_le }
  exact {
    (inferInstance : BooleanAlgebra (RegularOpen P)),
    (inferInstance : CompleteLattice (RegularOpen P)) with
    inf_sSup_le_iSup_inf := fun a S => by
      rw [inf_comm, ← le_himp_iff]
      apply sSup_le
      intro b hb
      exact le_himp_iff.mpr (by rw [inf_comm b a]; exact le_iSup₂ (f := fun b (_ : b ∈ S) => a ⊓ b) b hb)
    iInf_sup_le_sup_sInf := fun a S => by
      rw [← sdiff_le_iff]
      apply le_sInf
      intro b hb
      exact sdiff_le_iff.mpr (iInf₂_le (f := fun b (_ : b ∈ S) => a ⊔ b) b hb) }

namespace DenseSite

theorem mem_compl (b : RegularOpen P) (p : P) : p ∈ (bᶜ).val ↔ ∀ q ≤ p, q ∉ b.val := by
  change p ∈ (b.val)ᶜ ↔ _
  rw [← LowerSet.Iic_le,le_compl_iff_disjoint_right,disjoint_iff_inf_le]
  exact ⟨fun h q hq hb => h ⟨hq,hb⟩,fun h _ hq => (h _ hq.1 hq.2).elim⟩

def deciding (b : RegularOpen P) (p : P) : Sieve p where
  arrows := fun {q} _ => q ∈ b.val ∨ q ∈ (bᶜ).val
  downward_closed := fun h g => h.imp (b.val.lower (leOfHom g)) ((bᶜ).val.lower (leOfHom g))

theorem deciding_cover (b : RegularOpen P) (p : P) : deciding b p ∈ GrothendieckTopology.dense p := by
  intro q f
  by_cases h : ∃ r ≤ q, r ∈ b.val
  · obtain ⟨r,hr,hb⟩ := h
    exact ⟨r,homOfLE hr,Or.inl hb⟩
  · exact ⟨q,𝟙 q,Or.inr ((mem_compl b q).2 (fun r hr hb => h ⟨r,hr,hb⟩))⟩

variable (F : Sheaf (GrothendieckTopology.dense (C := P)) (Type v))
abbrev Section (p : P) := F.val.obj (op p)
abbrev restrict {p q : P} (h : q ≤ p) (x : Section F p) : Section F q := F.val.map (homOfLE h).op x

theorem restrict_restrict {p q r : P} (h : q ≤ p) (k : r ≤ q) (x : Section F p) :
    restrict F k (restrict F h x) = restrict F (k.trans h) x :=
  (FunctorToTypes.map_comp_apply F.val _ _ _).symm

theorem deciding_ext (b : RegularOpen P) {p : P} {x y : Section F p}
    (yes : ∀ q (h : q ≤ p), q ∈ b.val → restrict F h x = restrict F h y)
    (no : ∀ q (h : q ≤ p), q ∈ (bᶜ).val → restrict F h x = restrict F h y) : x = y := by
  apply ((isSheaf_iff_isSheaf_of_type _ _).1 F.cond _ (deciding_cover b p)).isSeparatedFor.ext
  intro q f hf
  exact hf.elim (yes q (leOfHom f)) (no q (leOfHom f))

theorem blend_exists (b : RegularOpen P) {p : P} (x y : Section F p) :
    ∃ z : Section F p, (∀ q (h : q ≤ p), q ∈ b.val → restrict F h z = restrict F h x) ∧
      ∀ q (h : q ≤ p), q ∈ (bᶜ).val → restrict F h z = restrict F h y := by
  classical
  let a : Presieve.FamilyOfElements F.val (deciding b p).arrows :=
    fun q f _ => if q ∈ b.val then F.val.map f.op x else F.val.map f.op y
  have ha : a.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible a).2
    intro q r f g hf
    change (if r ∈ b.val then _ else _) = F.val.map g.op (if q ∈ b.val then _ else _)
    rcases hf with hb|hb
    · have hr : r ∈ b.val := b.val.lower (leOfHom g) hb
      rw [if_pos hb,if_pos hr]
      exact FunctorToTypes.map_comp_apply F.val _ _ _
    · rw [if_neg ((mem_compl b q).1 hb q le_rfl),if_neg ((mem_compl b q).1 hb r (leOfHom g))]
      exact FunctorToTypes.map_comp_apply F.val _ _ _
  let hs := (isSheaf_iff_isSheaf_of_type _ _).1 F.cond _ (deciding_cover b p)
  refine ⟨hs.amalgamate a ha,?_,?_⟩
  · intro q h hb
    exact (hs.valid_glue ha (homOfLE h) (.inl hb)).trans (if_pos hb)
  · intro q h hb
    exact (hs.valid_glue ha (homOfLE h) (.inr hb)).trans (if_neg ((mem_compl b q).1 hb q le_rfl))

def blend (b : RegularOpen P) {p : P} (x y : Section F p) : Section F p :=
  (blend_exists F b x y).choose

theorem restrict_blend_of_mem (b : RegularOpen P) {p q : P} (h : q ≤ p) (x y : Section F p)
    (hb : q ∈ b.val) : restrict F h (blend F b x y) = restrict F h x :=
  (blend_exists F b x y).choose_spec.1 q h hb

theorem restrict_blend_of_mem_compl (b : RegularOpen P) {p q : P} (h : q ≤ p)
    (x y : Section F p) (hb : q ∈ (bᶜ).val) : restrict F h (blend F b x y) = restrict F h y :=
  (blend_exists F b x y).choose_spec.2 q h hb

theorem restrict_blend (b : RegularOpen P) {p q : P} (h : q ≤ p) (x y : Section F p) :
    restrict F h (blend F b x y) = blend F b (restrict F h x) (restrict F h y) := by
  apply deciding_ext F b
  · intro r k hb
    rw [restrict_blend_of_mem _ _ _ _ _ hb,restrict_restrict,restrict_restrict,restrict_blend_of_mem _ _ _ _ _ hb]
  · intro r k hb
    rw [restrict_blend_of_mem_compl _ _ _ _ _ hb,restrict_restrict,restrict_restrict,restrict_blend_of_mem_compl _ _ _ _ _ hb]

end DenseSite
end
end Cotorsion.Forcing
