import WvpCpc.Wilson.Cylinder
import WvpCpc.Wilson.Strength

namespace Cotorsion.Wilson

open Filter Set Function FirstOrder
universe u v w

/-- A representative of a term in the extender ultrapower. -/
structure Term (X : Type u) (Y : Type v) where
  val : (Y → X) → ZFSet.{w}
  finite : ∃ s : Finset Y, ∀ r t : Y → X, (∀ y ∈ s, r y = t y) → val r = val t

namespace Term
variable {X : Type u} {Y : Type v}

def const (z : ZFSet.{w}) : Term X Y := ⟨fun _ => z,∅,fun _ _ _ => rfl⟩

def ofTuple {n : ℕ} (b : Fin n → Y) (f : (Fin n → X) → ZFSet.{w}) : Term X Y := by
  classical
  exact ⟨fun r => f (r ∘ b),Finset.univ.image b,fun r t he =>
    congrArg f (funext fun i => he (b i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

/-- A finite family of terms has a single finite set of coordinates. -/
theorem common_support {ι : Type*} [Fintype ι] (f : ι → Term.{u,v,w} X Y) :
    ∃ s : Finset Y, ∀ r t : Y → X, (∀ y ∈ s, r y = t y) →
      (fun i => (f i).val r) = fun i => (f i).val t := by
  classical
  refine ⟨Finset.univ.biUnion (fun i => (f i).finite.choose),?_⟩
  intro r t he
  exact funext fun i => (f i).finite.choose_spec r t (fun y hy =>
    he y (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hy⟩))

noncomputable def applyFinite {ι : Type*} [Fintype ι] (g : (ι → ZFSet.{w}) → ZFSet.{w}) (f : ι → Term X Y) :
    Term X Y where
  val r := g fun i => (f i).val r
  finite := ⟨(common_support f).choose,fun r t h => congrArg g ((common_support f).choose_spec r t h)⟩

end Term

namespace Hom
variable {P Q : PStructure.{u}} (h : Hom P Q)

def termSetoid : Setoid (Term.{u,u,u} P.X Q.X) where
  r f g := f.val =ᶠ[h.assignmentUltrafilter] g.val
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl,Filter.EventuallyEq.symm,Filter.EventuallyEq.trans⟩

def Model := Quotient h.termSetoid

def termClass (f : Term.{u,u,u} P.X Q.X) : h.Model := Quotient.mk _ f

theorem class_eq (f g : Term.{u,u,u} P.X Q.X) :
    h.termClass f = h.termClass g ↔ f.val =ᶠ[h.assignmentUltrafilter] g.val := Quotient.eq

def modelMem (x y : h.Model) : Prop :=
  Quotient.liftOn₂ x y (fun f g => ∀ᶠ r in h.assignmentUltrafilter, f.val r ∈ g.val r) (by
    intro f g f' g' ef eg
    apply propext
    apply Filter.eventually_congr
    exact (ef.and eg).mono fun r ⟨hf,hg⟩ => by rw [hf,hg])

@[simp] theorem class_mem (f g : Term.{u,u,u} P.X Q.X) :
    h.modelMem (h.termClass f) (h.termClass g) ↔ ∀ᶠ r in h.assignmentUltrafilter, f.val r ∈ g.val r := Iff.rfl

instance modelStructure : setLanguage.Structure h.Model where
  RelMap | .mem => fun x => h.modelMem (x 0) (x 1)

private def varOf {α : Type*} : setLanguage.Term α → α
  | .var i => i
  | .func f _ => nomatch f

private theorem term_apply {M I : Type*} [setLanguage.Structure M] {m n : ℕ}
    (F : I → M) (a : Fin m → I) (b : Fin n → I) (t : setLanguage.Term (Fin m ⊕ Fin n)) :
    t.realize (Sum.elim (F ∘ a) (F ∘ b)) = F (Sum.elim a b (varOf t)) := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact nomatch f

private abbrev evalAt (r : Q.X → P.X) (f : Term.{u,u,u} P.X Q.X) := f.val r

/-- Łoś's theorem for Wilson's finite-coordinate term model. -/
theorem los {m n : ℕ} (φ : setLanguage.BoundedFormula (Fin m) n)
    (a : Fin m → Term P.X Q.X) (b : Fin n → Term P.X Q.X) :
    φ.Realize (h.termClass ∘ a) (h.termClass ∘ b) ↔
      ∀ᶠ r in h.assignmentUltrafilter, φ.Realize (evalAt r ∘ a) (evalAt r ∘ b) := by
  classical
  induction φ with
  | falsum => exact ⟨False.elim,fun h => h.exists.choose_spec⟩
  | equal s t =>
    simp only [Language.BoundedFormula.Realize,term_apply,class_eq]; rfl
  | rel R t =>
    cases R
    change h.modelMem ((t 0).realize (Sum.elim (h.termClass ∘ a) (h.termClass ∘ b)))
      ((t 1).realize (Sum.elim (h.termClass ∘ a) (h.termClass ∘ b))) ↔
      ∀ᶠ r : Q.X → P.X in h.assignmentUltrafilter,
        (t 0).realize (Sum.elim (evalAt r ∘ a) (evalAt r ∘ b)) ∈
        (t 1).realize (Sum.elim (evalAt r ∘ a) (evalAt r ∘ b))
    simp only [term_apply,class_mem]
  | imp φ ψ ih jh =>
    simp only [Language.BoundedFormula.Realize,ih b,jh b,Ultrafilter.eventually_imp]
  | @all n φ ih =>
    change (∀ y : h.Model, φ.Realize (h.termClass ∘ a) (Fin.snoc (h.termClass ∘ b) y)) ↔
      ∀ᶠ r in h.assignmentUltrafilter, ∀ y : ZFSet.{u}, φ.Realize (evalAt r ∘ a) (Fin.snoc (evalAt r ∘ b) y)
    have H (g : Term P.X Q.X) := ih (Fin.snoc b g)
    simp only [Fin.comp_snoc] at H
    constructor
    · intro hall
      let f : Fin m ⊕ Fin n → Term P.X Q.X := Sum.elim a b
      let pick (z : (Fin m ⊕ Fin n) → ZFSet.{u}) := Classical.epsilon fun y =>
        ¬ φ.Realize (z ∘ Sum.inl) (Fin.snoc (z ∘ Sum.inr) y)
      let g := Term.applyFinite pick f
      have hg := (H g).mp (hall (h.termClass g))
      apply hg.mono
      intro r hr y
      by_contra hn
      exact Classical.epsilon_spec (p := fun y : ZFSet.{u} =>
        ¬ φ.Realize (evalAt r ∘ a) (Fin.snoc (evalAt r ∘ b) y)) ⟨y,hn⟩ hr
    · intro hall y
      obtain ⟨g,rfl⟩ := Quotient.exists_rep y
      exact (H g).mpr (hall.mono fun r hr => hr (evalAt r g))

/-- The diagonal elementary embedding into the finite-coordinate ultrapower. -/
def diagonal : ZFSet.{u} ↪ₑ[setLanguage] h.Model where
  toFun z := h.termClass (Term.const z)
  map_formula' := by
    intro m φ x
    let a (i : Fin m) : Term P.X Q.X := Term.const (x i)
    have H := h.los φ a (Fin.elim0 : Fin 0 → Term P.X Q.X)
    change Language.Formula.Realize φ (h.termClass ∘ a) ↔ Language.Formula.Realize φ x
    rw [← Language.Formula.boundedFormula_realize_eq_realize φ (h.termClass ∘ a) (h.termClass ∘ Fin.elim0),H]
    have he (r : Q.X → P.X) : evalAt r ∘ a = x := rfl
    simp only [he,Language.Formula.boundedFormula_realize_eq_realize,eventually_const]

end Hom
end Cotorsion.Wilson
