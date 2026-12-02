import WvpCpc.Precover.AffineBasis
import Mathlib.Data.Fintype.EquivFin

namespace Cotorsion.PointedBasis
open Function Set
universe u v
noncomputable section
variable {D : Type u} [SemilatticeSup D] (P : PointedBasis.{u,v} D)

theorem exists_point_of_mem_support {i j : D} (h : i ≤ j) (x : P.Vec j) (b : P.B i)
    (hb : b ∈ (P.push h x).support) :
    ∃ c ∈ x.support, P.point h c = some b := by
  classical
  by_contra! hn
  have eqn : P.mask h b x = 0 := by
    ext c
    by_cases e : c ∈ x.support
    · simp [P.mask_apply,hn c e]
    · simp [P.mask_apply,Finsupp.not_mem_support_iff.mp e]
  have eqn' : P.mask (le_refl i) b (P.push h x) = 0 := by
    rw [P.mask_push (le_refl i) h,eqn,map_zero]
  apply Finsupp.mem_support_iff.mp hb
  simpa [P.mask_apply,P.point_self] using congrArg (fun v : P.Vec i => v b) eqn'

/-- Equation (1) in the proof of Theorem 2.1. -/
theorem linear_sections_zero (upper : ∀ f : ℕ → D, ∃ j, ∀ n, f n ≤ j)
    (noPoint : ∀ a : D, ¬ ∃ t : ∀ i : Ici a, P.B i.val,
      ∀ i j (h : i ≤ j), P.point (show i.val ≤ j.val from h) (t j) = some (t i))
    (s : P.linearSystem.Sections) (i₀ : D) : s.val i₀ = (0 : P.Vec i₀) := by
  classical
  by_contra hn
  let x (i : D) : P.Vec i := s.val i
  let S (i : D) := (x i).support
  have coh {i j : D} (h : i ≤ j) : P.push h (x j) = x i := s.prop _ _ h
  have lift {i j : D} (h : i ≤ j) (b : S i) : ∃ c : S j, P.point h c.val = some b.val := by
    have hb : b.val ∈ (P.push h (x j)).support := (coh h).symm ▸ b.prop
    obtain ⟨c,hc,he⟩ := P.exists_point_of_mem_support h _ _ hb
    exact ⟨⟨c,hc⟩,he⟩
  let f {i j : D} (h : i ≤ j) (b : S i) : S j := (lift h b).choose
  have spec {i j : D} (h : i ≤ j) (b : S i) : P.point h (f h b).val = some b.val := (lift h b).choose_spec
  have inj {i j : D} (h : i ≤ j) : Injective (f h) := by
    intro b c e
    apply Subtype.ext
    apply Option.some.inj
    rw [← spec h b,← spec h c,e]
  let size (i : D) := Fintype.card (S i)
  have mono {i j : D} (h : i ≤ j) : size i ≤ size j := Fintype.card_le_of_injective (f h) (inj h)
  let stage (n : ℕ) : D := if he : ∃ j, size j = n then he.choose else i₀
  obtain ⟨d,hd⟩ := upper stage
  let a := d ⊔ i₀
  have hmax (i : D) : size i ≤ size a := by
    have ex : ∃ j, size j = size i := ⟨i,rfl⟩
    have e : size (stage (size i)) = size i := by simpa only [stage,dif_pos ex] using ex.choose_spec
    exact e ▸ mono ((hd (size i)).trans (show d ≤ a from le_sup_left))
  have onto {i j : D} (hi : a ≤ i) (h : i ≤ j) : Surjective (f h) :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj h,le_antisymm (mono h) ((hmax j).trans (mono hi))⟩).2
  obtain ⟨b₀,hb₀⟩ := Finsupp.support_nonempty_iff.mpr hn
  let b : S a := f (show i₀ ≤ a from le_sup_right) ⟨b₀,hb₀⟩
  apply noPoint a
  refine ⟨fun i => (f i.prop b).val,fun i j h => ?_⟩
  obtain ⟨y,hy⟩ := onto i.prop (show i.val ≤ j.val from h) (f j.prop b)
  have e : P.point i.prop y.val = some b.val := by
    have eqn := spec j.prop b
    rw [P.point_comp i.prop h,← hy,spec h y] at eqn
    exact eqn
  obtain ⟨z,hz⟩ := onto (le_refl a) i.prop y
  have ez : z = b := Subtype.ext (Option.some.inj ((spec i.prop z).symm.trans (hz ▸ e)))
  change P.point h (f j.prop b).val = some (f i.prop b).val
  rw [← hy,spec h y,← hz,ez]

end
end Cotorsion.PointedBasis
