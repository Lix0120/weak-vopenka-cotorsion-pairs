import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace Cotorsion.Wilson
open Cardinal Set Function
universe u
noncomputable section

private theorem representatives {I A : Type u} (hs : #I ≤ #A) (e : I → A ↪ A) :
    ∃ t : I → A, Injective t ∧ ∀ i, ∃ a, t i = e i a := by
  classical
  let J := (#I).ord.toType
  let q : J ≃ I := (Cardinal.eq.mp (mk_ord_toType (#I))).some
  have fresh (i : J) (f : Iio i → A) : ∃ a, e (q i) a ∉ Set.range f := by
    by_contra! hc
    choose k hk using hc
    have hinj : Injective k := fun a b eq => (e (q i)).injective ((hk a).symm.trans ((congrArg f eq).trans (hk b)))
    exact (not_le_of_gt (mk_Iio_ord_toType i)) ((hs.trans (mk_le_of_injective hinj)))
  let step (i : J) (prev : ∀ j : J, j < i → A) := e (q i) ((fresh i (fun j => prev j.val j.prop)).choose)
  let p : J → A := wellFounded_lt.fix (C := fun _ => A) step
  have peq (i : J) : p i = step i (fun j _ => p j) := WellFounded.fix_eq _ _ _
  have pne {i j : J} (hij : i < j) : p j ≠ p i := by
    nth_rewrite 1 [peq j]
    exact fun he => (fresh j (fun k => p k.val)).choose_spec ⟨⟨i,hij⟩,he.symm⟩
  have pi : Injective p := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (pne h he.symm).elim
    · exact h
    · exact (pne h he).elim
  refine ⟨p ∘ q.symm,pi.comp q.symm.injective,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := q.surjective i
  rw [Function.comp_apply,q.symm_apply_apply,peq]
  exact ⟨_,rfl⟩

/-- An ω-Jónsson operation at every infinite cardinal θ with 2^θ ≤ θ^ℵ₀. -/
theorem exists_jonsson {X : Type u} [Infinite X] (hs : #(Set X) ≤ #(ℕ → X)) :
    ∃ F : (ℕ → X) → X, ∀ (g : X ↪ X) (z : X), ∃ s : ℕ → X, F (g ∘ s) = z := by
  classical
  let I := (X ↪ X) × X
  have hInf := aleph0_le_mk X
  have hsz : #I ≤ #(ℕ → X) := by
    apply le_trans _ hs
    change #((X ↪ X) × X) ≤ #(Set X)
    rw [mk_prod,mk_set,lift_id,lift_id]
    calc
      #(X ↪ X) * #X ≤ #(X → X) * (2 ^ #X) := mul_le_mul' (mk_embedding_le_arrow _ _) (cantor _).le
      _ = 2 ^ #X := by
        simp only [mk_arrow,lift_id,power_self_eq hInf,mul_eq_self (hInf.trans (cantor _).le)]
  let e (i : I) : (ℕ → X) ↪ (ℕ → X) := ⟨fun t => i.1 ∘ t,fun _ _ eq => funext (fun n => i.1.injective (congrFun eq n))⟩
  obtain ⟨t,ht,hr⟩ := representatives hsz e
  let F := Function.extend t Prod.snd (fun _ => Classical.arbitrary X)
  refine ⟨F,fun g z => ?_⟩
  obtain ⟨s,hs⟩ := hr (g,z)
  refine ⟨s,?_⟩
  change F (e (g,z) s) = z
  rw [← hs]
  exact ht.extend_apply Prod.snd (fun _ => Classical.arbitrary X) (g,z)

/-- The successive power sets of A. -/
def iterPower (A : Type u) : ℕ → Type u
  | 0 => A
  | n+1 => Set (iterPower A n)

abbrev powerUnion (A : Type u) := Σ n, iterPower A n

instance (A : Type u) : Infinite (powerUnion A) :=
  Infinite.of_injective (fun n : ℕ => (⟨n+1,(∅ : Set (iterPower A n))⟩ : powerUnion A))
    (fun _ _ he => Nat.succ.inj (congrArg Sigma.fst he))

/-- A subset of the union of successive power sets is coded by its countably many slices. -/
theorem powerUnion_size (A : Type u) : #(Set (powerUnion A)) ≤ #(ℕ → powerUnion A) := by
  let code (S : Set (powerUnion A)) (n : ℕ) : powerUnion A := ⟨n+1,{x : iterPower A n | (⟨n,x⟩ : powerUnion A) ∈ S}⟩
  apply mk_le_of_injective (f := code)
  intro S T he
  ext ⟨n,x⟩
  have es := sigma_mk_injective (congrFun he n)
  exact Set.ext_iff.mp (show {a : iterPower A n | (⟨n,a⟩ : powerUnion A) ∈ S} = _ from es) x

theorem powerUnion_jonsson (A : Type u) :
    ∃ F : (ℕ → powerUnion A) → powerUnion A, ∀ (g : powerUnion A ↪ powerUnion A) (z),
      ∃ s : ℕ → powerUnion A, F (g ∘ s) = z := exists_jonsson (powerUnion_size A)

/-- Every set embeds into an ordinal carrying an ω-Jónsson operation. -/
theorem exists_ordinal_jonsson (D : Type u) :
    ∃ (θ : Ordinal.{u}) (_ : D ↪ θ.toType) (F : (ℕ → θ.toType) → θ.toType),
      ∀ (g : θ.toType ↪ θ.toType) (z), ∃ s : ℕ → θ.toType, F (g ∘ s) = z := by
  classical
  let θ := (#(powerUnion D)).ord
  have he : #θ.toType = #(powerUnion D) := mk_ord_toType _
  let e := (Cardinal.eq.mp he).some
  letI := Infinite.of_injective _ e.symm.injective
  have hs : #(Set θ.toType) ≤ #(ℕ → θ.toType) := by
    simpa only [mk_set,mk_arrow,he] using powerUnion_size D
  obtain ⟨F,hF⟩ := exists_jonsson hs
  exact ⟨θ,⟨fun d => e.symm (⟨0,d⟩ : powerUnion D),fun _ _ h => sigma_mk_injective (e.symm.injective h)⟩,F,hF⟩

end
end Cotorsion.Wilson
