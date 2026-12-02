import WvpCpc.Wilson.WellFounded
import Mathlib.Data.Fin.VecNotation

namespace Cotorsion.Wilson.Hom
open Filter Set Function FirstOrder
universe u
noncomputable section
variable {P Q : PStructure.{u}} (h : Hom P Q)

/-- Wilson, Claim 3.6. Every element of the term model has a small set of predecessors. -/
instance smallPred (x : h.Model) : Small.{u} {y : h.Model // h.modelMem y x} := by
  classical
  let f := Quotient.out x
  let D := insert (∅ : ZFSet.{u}) (ZFSet.sUnion (ZFSet.range f.val))
  let g (y : {z // h.modelMem z x}) := Quotient.out y.val
  let trunc (z : ZFSet.{u}) : D.toSet := if hz : z ∈ D then ⟨z,hz⟩ else ⟨∅,by change (∅ : ZFSet.{u}) ∈ (insert (∅ : ZFSet.{u}) (ZFSet.sUnion (ZFSet.range f.val)) : ZFSet.{u}); simp⟩
  let enc (y : {z // h.modelMem z x}) (r : Q.X → P.X) := trunc ((g y).val r)
  have ht (y : {z // h.modelMem z x}) : ∀ᶠ r in h.assignmentUltrafilter, (enc y r).val = (g y).val r := by
    have hy : h.modelMem (h.termClass (g y)) (h.termClass f) := by
      change h.modelMem (Quotient.mk _ y.val.out) (Quotient.mk _ x.out)
      rw [Quotient.out_eq,Quotient.out_eq]; exact y.2
    apply ((h.class_mem _ _).mp hy).mono
    intro r hr
    have hd : (g y).val r ∈ D := ZFSet.mem_insert_of_mem _ (ZFSet.mem_sUnion.mpr ⟨_,ZFSet.mem_range.mpr ⟨r,rfl⟩,hr⟩)
    simp only [enc,trunc,dif_pos hd]
  apply small_of_injective (f := enc)
  intro y z he
  apply Subtype.ext
  rw [← Quotient.out_eq y.val,← Quotient.out_eq z.val]
  apply (h.class_eq (g y) (g z)).mpr
  exact ((ht y).and (ht z)).mono fun r ⟨h₁,h₂⟩ => h₁.symm.trans ((congrArg Subtype.val (congrFun he r)).trans h₂)

/-- Extensionality of the model membership relation. -/
theorem model_ext {x y : h.Model} (he : ∀ z, h.modelMem z x ↔ h.modelMem z y) : x = y := by
  classical
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  apply (h.class_eq f g).mpr
  let pick (a : Fin 2 → ZFSet.{u}) := Classical.epsilon fun z => ¬ (z ∈ a 0 ↔ z ∈ a 1)
  let k := Term.applyFinite pick (![f,g] : Fin 2 → Term P.X Q.X)
  have hk (r : Q.X → P.X) (hn : f.val r ≠ g.val r) : ¬ ((k.val r ∈ f.val r) ↔ (k.val r ∈ g.val r)) := by
    apply Classical.epsilon_spec (p := fun z => ¬ (z ∈ f.val r ↔ z ∈ g.val r))
    by_contra! contra
    exact hn (ZFSet.ext contra)
  have eq := he (h.termClass k)
  change ((∀ᶠ r in h.assignmentUltrafilter, k.val r ∈ f.val r) ↔ ∀ᶠ r in h.assignmentUltrafilter, k.val r ∈ g.val r) at eq
  have hl := (Ultrafilter.eventually_imp.mpr eq.mp).and (Ultrafilter.eventually_imp.mpr eq.mpr)
  exact hl.mono fun r ⟨h₁,h₂⟩ => by by_contra hn; exact hk r hn ⟨h₁,h₂⟩

/-- The Mostowski collapse of the well-founded, set-like term model. -/
def collapse (x : h.Model) : ZFSet.{u} :=
  h.modelMem_wf.fix (C := fun _ => ZFSet.{u})
    (fun x rec => ZFSet.range fun y : {z // h.modelMem z x} => rec y.val y.2) x

theorem mem_collapse {x : h.Model} {z : ZFSet.{u}} :
    z ∈ h.collapse x ↔ ∃ y, h.modelMem y x ∧ h.collapse y = z := by
  conv_lhs => rw [collapse,WellFounded.fix_eq]
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨y,e⟩ => ⟨y.val,y.2,e⟩,fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,e⟩⟩

theorem collapse_injective : Injective h.collapse := by
  intro x
  induction x using h.modelMem_wf.induction with
  | h x ih =>
    intro y e
    apply h.model_ext
    intro z
    constructor
    · intro hz
      have hz' : h.collapse z ∈ h.collapse y := e ▸ (h.mem_collapse.mpr ⟨z,hz,rfl⟩)
      obtain ⟨v,hv,ev⟩ := h.mem_collapse.mp hz'
      exact ih z hz ev.symm ▸ hv
    · intro hz
      have hz' : h.collapse z ∈ h.collapse x := e.symm ▸ (h.mem_collapse.mpr ⟨z,hz,rfl⟩)
      obtain ⟨v,hv,ev⟩ := h.mem_collapse.mp hz'
      exact ih v hv ev ▸ hv

@[simp] theorem collapse_mem_collapse {x y : h.Model} :
    h.collapse x ∈ h.collapse y ↔ h.modelMem x y := by
  rw [h.mem_collapse]
  exact ⟨fun ⟨z,hz,e⟩ => h.collapse_injective e ▸ hz,fun hx => ⟨x,hx,rfl⟩⟩

def target : Set ZFSet.{u} := Set.range h.collapse

theorem target_transitive {x y : ZFSet.{u}} (hy : y ∈ h.target) (hx : x ∈ y) : x ∈ h.target := by
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨w,_,ew⟩ := h.mem_collapse.mp hx
  exact ⟨w,ew⟩

def collapseEquiv : h.Model ≃[setLanguage] h.target where
  toEquiv := Equiv.ofInjective _ h.collapse_injective
  map_fun' := fun {_} f => nomatch f
  map_rel' := fun {_} r => by cases r; exact fun a => h.collapse_mem_collapse

/-- Wilson, Claim 3.8. The collapsed diagonal is an elementary embedding. -/
def embedding : ZFSet.{u} ↪ₑ[setLanguage] h.target := h.collapseEquiv.toElementaryEmbedding.comp h.diagonal

@[simp] theorem embedding_val (z : ZFSet.{u}) : (h.embedding z).val = h.collapse (h.termClass (Term.const z)) := rfl

end
end Cotorsion.Wilson.Hom
