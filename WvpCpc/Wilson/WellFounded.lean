import WvpCpc.Wilson.Term
import Mathlib.Order.Filter.Finite
import Mathlib.Order.WellFounded
import Mathlib.Data.List.Infix

namespace Cotorsion.Wilson
open Filter Function Set
universe u

private theorem exists_schedule {X Y : Type u} (f : ℕ → Term.{u,u,u} X Y) (y₀ : Y) :
    ∃ b : ℕ → Word Y, (StrictMono fun n => (b n).1) ∧
      (∀ {i j}, i < j → properPrefix (b i) (b j)) ∧
      ∀ i (r t : Y → X), r ∘ (b i).2 = t ∘ (b i).2 → (f i).val r = (f i).val t := by
  classical
  let D (n : ℕ) := y₀ :: (f n).finite.choose.toList
  let L : ℕ → List Y := Nat.rec (D 0) fun n l => l ++ D (n+1)
  have succL (n : ℕ) : L (n+1) = L n ++ D (n+1) := rfl
  have size : StrictMono (fun n => (L n).length) := strictMono_nat_of_lt_succ (fun n => by
    rw [succL,List.length_append]; simp [D])
  have hprefix {i j : ℕ} (h : i ≤ j) : L i <+: L j := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨[],(List.append_nil _ )⟩
    | succ j _ ih => exact ih.trans ⟨D (j+1),rfl⟩
  refine ⟨fun n => ⟨(L n).length,(L n).get⟩,size,?_,?_⟩
  · intro i j hij
    exact ⟨size hij,fun p => (hprefix hij.le).getElem p.2⟩
  · intro i r t he
    apply (f i).finite.choose_spec r t
    intro y hy
    have hd : y ∈ D i := List.mem_cons_of_mem _ ((Finset.mem_toList).mpr hy)
    have hl : y ∈ L i := by
      cases i with
      | zero => exact hd
      | succ i => rw [succL]; exact List.mem_append.mpr (Or.inr hd)
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hl
    simpa only [Function.comp_apply,hk] using congrFun he k

namespace Hom
variable {P Q : PStructure.{u}} (h : Hom P Q)

private theorem tree_wf (f : ℕ → Term.{u,u,u} P.X Q.X) (b : ℕ → Word Q.X)
    (lengths : StrictMono fun n => (b n).1)
    (hprefix : ∀ {i j}, i < j → properPrefix (b i) (b j))
    (support : ∀ i (r t : Q.X → P.X), r ∘ (b i).2 = t ∘ (b i).2 → (f i).val r = (f i).val t)
    (G : ℕ → (Q.X → P.X) → Prop)
    (decr : ∀ {i j r}, i < j → G j r → ((f j).val r).rank < ((f i).val r).rank) :
    WF {s : Word P.X | ∃ i r, s = mapWord r (b i) ∧ G i r} := by
  classical
  let A := {s : Word P.X | ∃ i r, s = mapWord r (b i) ∧ G i r}
  let ix (s : A) := s.2.choose
  let r (s : A) := s.2.choose_spec.choose
  have repr (s : A) : (s : Word P.X) = mapWord (r s) (b (ix s)) := s.2.choose_spec.choose_spec.1
  have good (s : A) : G (ix s) (r s) := s.2.choose_spec.choose_spec.2
  let rank (s : A) := ((f (ix s)).val (r s)).rank
  apply Subrelation.wf (r := fun a b : A => rank a < rank b) _ (InvImage.wf rank wellFounded_lt)
  intro t s hst
  change properPrefix s.1 t.1 at hst
  rw [repr s,repr t] at hst
  obtain ⟨hlt,hcoords⟩ := hst
  have hij := lengths.lt_iff_lt.mp hlt
  obtain ⟨_,hp⟩ := hprefix hij
  have agree : r s ∘ (b (ix s)).2 = r t ∘ (b (ix s)).2 := funext fun k => by
    change r s ((b (ix s)).2 k) = r t ((b (ix s)).2 k)
    exact (hcoords k).trans (congrArg (r t) (hp k).symm)
  change ((f (ix t)).val (r t)).rank < ((f (ix s)).val (r s)).rank
  rw [support _ _ _ agree]
  exact decr hij (good t)

/-- Wilson, Claim 3.5.  The membership relation on the finite-coordinate term model is well-founded. -/
theorem modelMem_wf : WellFounded h.modelMem := by
  classical
  apply WellFounded.wellFounded_iff_no_descending_seq.mpr
  refine ⟨fun ⟨x,hx⟩ => ?_⟩
  let f (n : ℕ) : Term P.X Q.X := Quotient.out (x n)
  have hf (n : ℕ) : h.termClass (f n) = x n := Quotient.out_eq _
  have steps (n : ℕ) : ∀ᶠ r in h.assignmentUltrafilter, (f (n+1)).val r ∈ (f n).val r :=
    (h.class_mem _ _).mp (by rw [hf,hf]; exact hx n)
  cases isEmpty_or_nonempty Q.X with
  | inl hempty =>
    let r₀ : Q.X → P.X := fun y => isEmptyElim y
    refine (WellFounded.wellFounded_iff_no_descending_seq.mp ZFSet.mem_wf).elim ?_
    refine ⟨fun n => (f n).val r₀,fun n => ?_⟩
    obtain ⟨r,hr⟩ := (steps n).exists
    rwa [Subsingleton.elim r r₀] at hr
  | inr hne =>
    obtain ⟨b,lengths,hprefix,support⟩ := exists_schedule f hne.some
    let G (j : ℕ) (r : Q.X → P.X) := ∀ i : Fin j, ((f j).val r).rank < ((f i.val).val r).rank
    have dec {i j : ℕ} (hij : i < j) : ∀ᶠ r in h.assignmentUltrafilter, ((f j).val r).rank < ((f i).val r).rank := by
      induction j, hij using Nat.le_induction with
      | base => exact (steps i).mono fun _ => ZFSet.rank_lt_of_mem
      | succ j _ ih => exact ((steps j).and ih).mono fun _ ⟨hs,hi⟩ => (ZFSet.rank_lt_of_mem hs).trans hi
    have large (j : ℕ) : ∀ᶠ r in h.assignmentUltrafilter, G j r :=
      Filter.eventually_all.mpr fun i => dec i.2
    let A := {s : Word P.X | ∃ i r, s = mapWord r (b i) ∧ G i r}
    have wa : WF A := tree_wf f b lengths hprefix support G (fun hij hg => hg ⟨_,hij⟩)
    have positive (i : ℕ) : b i ∈ h.map A := by
      let S : Set (Fin (b i).1 → P.X) := {t | ∃ r, t = r ∘ (b i).2 ∧ G i r}
      have hs : S ∈ h.ultrafilter (b i).2 := (h.cylinder_mem _ _).mp ((large i).mono fun r hr => ⟨r,rfl,hr⟩)
      apply h.monotone (b := A) (a := slice S) _ ((h.mem_ultrafilter _ _).mp hs)
      rintro _ ⟨t,⟨r,rfl,hr⟩,rfl⟩
      exact ⟨i,r,rfl,hr⟩
    exact (WellFounded.wellFounded_iff_no_descending_seq.mp (h.wf A wa)).elim
      ⟨fun i => ⟨b i,positive i⟩,fun i => hprefix (Nat.lt_succ_self i)⟩

end Hom
end Cotorsion.Wilson
