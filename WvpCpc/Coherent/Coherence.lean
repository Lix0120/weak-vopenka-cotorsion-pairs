import WvpCpc.Coherent.EndHom
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.SetTheory.Cardinal.Finsupp

namespace Cotorsion.Coherent
open Cardinal LinearMap
universe u
variable {A : Type u} [Ring A] (U : Type u) [AddCommGroup U] [Module A U]
noncomputable section

abbrev Index (U : Type u) := Set (ℕ ⊕ U)
abbrev LargeSum (U : Type u) [AddCommGroup U] := Index U →₀ U
private abbrev EndOp := (Module.End A (LargeSum U))ᵐᵒᵖ

theorem size_largeSum : #(LargeSum U) ≤ #(Index U) := by
  classical
  cases subsingleton_or_nontrivial U with
  | inl h => exact mk_le_of_injective (f := fun _ : LargeSum U => (∅ : Index U)) (fun _ _ _ => Subsingleton.elim _ _)
  | inr h =>
    rw [mk_finsupp_of_infinite]
    refine max_le le_rfl ?_
    exact (mk_le_of_injective (Sum.inr_injective (α := ℕ))).trans ((cantor _).le.trans_eq mk_set.symm)

theorem hom_count (n : ℕ) (L : Submodule A (Fin n → LargeSum U)) : #(U →ₗ[A] L) ≤ #(Index U) := by
  let D := ℕ ⊕ U
  have hD : #U ≤ #D := mk_le_of_injective (Sum.inr_injective (α := ℕ))
  have hinf := aleph0_le_mk (Index U)
  have hpow : #(Fin n → LargeSum U) ≤ #(Index U) := by
    rw [mk_arrow,mk_fin,lift_uzero,lift_natCast]
    exact (power_le_power_right (size_largeSum U)).trans (power_nat_le hinf)
  calc #(U →ₗ[A] L) ≤ #(U → L) := mk_le_of_injective DFunLike.coe_injective
       _ ≤ #(Index U) ^ #U := by rw [mk_arrow,lift_id,lift_id]; exact power_le_power_right ((mk_subtype_le _).trans hpow)
       _ ≤ #(Index U) ^ #D := power_le_power_left (ne_of_gt (aleph0_pos.trans_le hinf)) hD
       _ = #(Index U) := by change ( # (Set D) ) ^ #D = # (Set D); rw [mk_set,← power_mul,mul_eq_self (aleph0_le_mk D)]

theorem universal_map {n : ℕ} (L : Submodule A (Fin n → LargeSum U)) :
    ∃ q : LargeSum U →ₗ[A] L, ∀ f : LargeSum U →ₗ[A] L, ∃ s : Module.End A (LargeSum U), q.comp s = f := by
  classical
  obtain ⟨e⟩ : Nonempty ((U →ₗ[A] L) ↪ Index U) := hom_count U n L
  let g := Function.invFun e
  let q := Finsupp.lsum ℤ g
  refine ⟨q,fun f => ?_⟩
  let b i := e (f.comp (Finsupp.lsingle i))
  let s : Module.End A (LargeSum U) := Finsupp.lsum ℤ (fun i => Finsupp.lsingle (b i))
  refine ⟨s, Finsupp.lhom_ext (fun i v => ?_)⟩
  change q ((Finsupp.lsum ℤ _) (Finsupp.single i v)) = _
  rw [Finsupp.lsum_single]
  change (Finsupp.lsum ℤ g) (Finsupp.single (b i) v) = _
  rw [Finsupp.lsum_single]
  exact LinearMap.congr_fun (Function.leftInverse_invFun e.injective (f.comp (Finsupp.lsingle i))) v

/-- Every finitely generated right ideal has a finite presentation. -/
def RightCoherent (S : Type u) [Ring S] := ∀ L : Ideal Sᵐᵒᵖ, L.FG → Module.FinitePresentation Sᵐᵒᵖ L

local notation "G" => LargeSum U
local notation "S" => EndOp (A := A) U

def row {n : ℕ} (f : Fin n → S) : (Fin n → G) →ₗ[A] G :=
  ∑ i, (f i).unop.comp (LinearMap.proj i)

theorem row_apply {n : ℕ} (f : Fin n → S) (v : Fin n → G) : row U f v = ∑ i, (f i).unop (v i) := by
  simp [row]

theorem relation_apply {n : ℕ} (f z : Fin n → S) (v : G) :
    (Fintype.linearCombination S ℤ f z).unop v = row U f (fun i => (z i).unop v) := by
  rw [row_apply,Fintype.linearCombination_apply,Finset.unop_sum]
  simp only [LinearMap.sum_apply]
  rfl

theorem relations_fg {n : ℕ} (f : Fin n → S) : (LinearMap.ker (Fintype.linearCombination S ℤ f)).FG := by
  let L := LinearMap.ker (row U f)
  obtain ⟨q,hq⟩ := universal_map U L
  let y (i : Fin n) : S := MulOpposite.op (((LinearMap.proj i).comp L.subtype).comp q)
  have hy : y ∈ LinearMap.ker (Fintype.linearCombination S ℤ f) := by
    apply MulOpposite.unop_injective
    apply LinearMap.ext
    intro v
    change (Fintype.linearCombination S ℤ f y).unop v = 0
    rw [relation_apply]
    exact (q v).prop
  have he : LinearMap.ker (Fintype.linearCombination S ℤ f) = Submodule.span S {y} := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)
    intro z hz
    let a : G →ₗ[A] (Fin n → G) := LinearMap.pi (fun i => (z i).unop)
    have ha (v : G) : a v ∈ L := by
      change row U f (fun i => (z i).unop v) = 0
      rw [← relation_apply,show Fintype.linearCombination S ℤ f z = 0 from hz]
      rfl
    obtain ⟨s,hs⟩ := hq (a.codRestrict L ha)
    apply Submodule.mem_span_singleton.mpr
    refine ⟨MulOpposite.op s,funext fun i => MulOpposite.unop_injective (LinearMap.ext fun v => ?_)⟩
    exact congrArg (fun x : L => x.val i) (LinearMap.congr_fun hs v)
  rw [he]
  exact Submodule.fg_span_singleton _

theorem end_rightCoherent : RightCoherent (Module.End A (LargeSum U)) := by
  intro L hL
  obtain ⟨n,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hL
  let l := Fintype.linearCombination S ℤ f
  have hr : LinearMap.range l = L := (Fintype.range_linearCombination S f).trans hf
  let p := l.codRestrict L (fun v => hr ▸ LinearMap.mem_range_self l v)
  have hp : Function.Surjective p := by
    intro x
    have hx : x.val ∈ LinearMap.range l := by rw [hr]; exact x.prop
    obtain ⟨v,hv⟩ := hx
    exact ⟨v,Subtype.ext hv⟩
  have hk : (LinearMap.ker p).FG := by
    dsimp only [p]
    rw [LinearMap.ker_codRestrict]
    exact relations_fg U f
  exact Module.finitePresentation_of_free_of_surjective (R := S) (M := Fin n → S) (N := L) p hp hk

end
end Cotorsion.Coherent
