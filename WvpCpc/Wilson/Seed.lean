import WvpCpc.Wilson.Collapse

namespace Cotorsion.Wilson
open Filter Function Set
universe u

private theorem mem_bounded_snoc {X : Type u} (E : X → X → Prop) {n : ℕ} (A : Set (Word X)) (b : Fin n → X) (y : X) :
    (⟨n+1,Fin.snoc b y⟩ : Word X) ∈ bounded E n A ↔ ∃ z, E z y ∧ (⟨n+1,Fin.snoc b z⟩ : Word X) ∈ A := by
  constructor
  · rintro ⟨b',y',eq,z,hz,ha⟩
    have e := sigma_mk_injective eq
    have eb : b = b' := by simpa using congrArg (fun t : Fin (n+1) → X => Fin.init t) e
    have ey : y = y' := by simpa using congrFun e (Fin.last n)
    subst b'; subst y'; exact ⟨z,hz,ha⟩
  · rintro ⟨z,hz,ha⟩
    exact ⟨b,y,rfl,z,hz,ha⟩

namespace Hom

variable {P Q : PStructure.{u}} (h : Hom P Q)

/-- The action of h on any set of words, evaluated at a given tuple. -/
theorem eval_map {n : ℕ} (b : Fin n → Q.X) (A : Set (Word P.X)) :
    (⟨n,b⟩ : Word Q.X) ∈ h.map A ↔ ∀ᶠ r in h.assignmentUltrafilter, (⟨n,r ∘ b⟩ : Word P.X) ∈ A := by
  let s := {a : Fin n → P.X | (⟨n,a⟩ : Word P.X) ∈ A}
  have es : slice s = A ∩ Wilson.level _ n := by
    ext ⟨m,a⟩
    constructor
    · rintro ⟨t,ht,e⟩
      exact e ▸ ⟨ht,rfl⟩
    · rintro ⟨ha,(rfl : m = n)⟩
      exact ⟨a,ha,rfl⟩
  change _ ↔ (fun r : Q.X → P.X => r ∘ b) ⁻¹' s ∈ h.assignmentUltrafilter
  rw [h.cylinder_mem,h.mem_ultrafilter,es,h.inter,h.level]
  exact ⟨fun ha => ⟨ha,rfl⟩,And.left⟩

/-- Wilson's bounded projection operator on a finite tuple of coordinates. -/
theorem bounded_eventually {n : ℕ} (b : Fin n → Q.X) (y : Q.X) (p : (Fin n → P.X) → P.X → Prop) :
    (∀ᶠ r in h.assignmentUltrafilter, ∃ z, P.E z (r y) ∧ p (r ∘ b) z) ↔
      ∃ z, Q.E z y ∧ ∀ᶠ r in h.assignmentUltrafilter, p (r ∘ b) (r z) := by
  let A := slice {a : Fin (n+1) → P.X | p (Fin.init a) (a (Fin.last n))}
  have ha (a : Fin n → P.X) (v : P.X) : (⟨n+1,Fin.snoc a v⟩ : Word P.X) ∈ A ↔ p a v := by
    simp [A]
  have H := h.eval_map (Fin.snoc b y) (Wilson.bounded P.E n A)
  rw [h.bounded n A (slice_subset _),mem_bounded_snoc] at H
  simp only [Fin.comp_snoc,mem_bounded_snoc,ha] at H
  rw [← H]
  exact exists_congr fun z => and_congr_right fun _ => by
    simpa only [Fin.comp_snoc,ha] using h.eval_map (Fin.snoc b z) A

include h in
theorem tuple_rep (f : Term.{u,u,u} P.X Q.X) :
    ∃ (n : ℕ) (b : Fin n → Q.X) (g : (Fin n → P.X) → ZFSet.{u}), ∀ r, f.val r = g (r ∘ b) := by
  classical
  let s := f.finite.choose
  let e := (Fintype.equivFin s).symm
  let b : Fin (Fintype.card s) → Q.X := fun i => (e i).1
  let r₀ := (Filter.nonempty_of_mem (Filter.univ_mem (f := h.assignmentUltrafilter.toFilter))).choose
  refine ⟨_,b,fun a => f.val (Function.extend b a r₀),fun r => f.finite.choose_spec r _ ?_⟩
  intro y hy
  let i := e.symm ⟨y,hy⟩
  have hi : b i = y := congrArg Subtype.val (e.apply_symm_apply _)
  rw [← hi]
  have hb : Injective b := Subtype.val_injective.comp e.injective
  exact (Function.Injective.extend_apply (f := b) hb (r ∘ b) r₀ i).symm

/-- The one-coordinate term for y. -/
def seed (i : P.X → ZFSet.{u}) (y : Q.X) : h.Model :=
  h.termClass (Term.ofTuple (fun _ : Fin 1 => y) (fun a => i (a 0)))

theorem mem_seed (i : P.X → ZFSet.{u}) (hi : ∀ x z, z ∈ i x ↔ ∃ t, P.E t x ∧ i t = z)
    (a : h.Model) (y : Q.X) :
    h.modelMem a (h.seed i y) ↔ ∃ z, Q.E z y ∧ a = h.seed i z := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep a
  obtain ⟨n,b,g,hg⟩ := h.tuple_rep f
  change (∀ᶠ r in h.assignmentUltrafilter, f.val r ∈ i (r y)) ↔ ∃ z, Q.E z y ∧ h.termClass f = h.seed i z
  have he (z : Q.X) : h.termClass f = h.seed i z ↔ ∀ᶠ r in h.assignmentUltrafilter, f.val r = i (r z) := h.class_eq _ _
  simp only [he,hi,hg,eq_comm (a := i _)]
  exact h.bounded_eventually b y (fun a z => g a = i z)

/-- Wilson, Claim 3.9. The collapsed seed is the original member of the target transitive set. -/
theorem collapse_seed (i : P.X → ZFSet.{u}) (j : Q.X → ZFSet.{u})
    (hi : ∀ x z, z ∈ i x ↔ ∃ t, P.E t x ∧ i t = z)
    (hj : ∀ x z, z ∈ j x ↔ ∃ t, Q.E t x ∧ j t = z) (y : Q.X) :
    h.collapse (h.seed i y) = j y := by
  have wf : WellFounded Q.E := Subrelation.wf (fun {x y} hxy => (hj y _).mpr ⟨x,hxy,rfl⟩) (InvImage.wf j ZFSet.mem_wf)
  induction y using wf.induction with
  | h y ih =>
    apply ZFSet.ext
    intro z
    rw [h.mem_collapse,hj]
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨v',hvy,rfl⟩ := (h.mem_seed i hi v y).mp hv
      exact ⟨v',hvy,(ih v' hvy).symm⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨h.seed i t,(h.mem_seed i hi _ _).mpr ⟨t,ht,rfl⟩,ih t ht⟩

end Hom
end Cotorsion.Wilson
