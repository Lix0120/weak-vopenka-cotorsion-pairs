import WvpCpc.GBC.DiagramHistory
import WvpCpc.GBC.ClassConditions

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

namespace Model
noncomputable section

def identity (X : M) := h.table h.second h.classMap_second X X

theorem classMap_identity : h.ClassMap h.identity := Model.ClassMap.table h h.classMap_second h.classMap_id

theorem identity_value {X x : M} (hx : r x X) : h.value (h.identity X) x = x := by
  simp [identity,h.table_val _ _ _ _ hx]

theorem identity_function (X : M) : IsFunction r X X (h.identity X) := by
  obtain ⟨_,ht,_⟩ := h.table_function h.classMap_second X X
  apply h.IsFunction_of_values ht
  intro x hx
  change r (h.value (h.identity X) x) X
  rwa [h.identity_value hx]

private def compValue (p : M) := h.value (h.second (h.first p)) (h.value (h.first (h.first p)) (h.second p))
private theorem classMap_compValue : h.ClassMap h.compValue :=
  Model.ClassMap.apply h (h.classMap_first.comp h h.classMap_second) (Model.ClassMap.apply h (h.classMap_first.comp h h.classMap_first) h.classMap_second)

def compose (f g : M) := h.table h.compValue h.classMap_compValue (h.opair f g) (h.domain f)

theorem classMap_compose {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) : h.ClassMap (fun x => h.compose (f x) (g x)) := by
  have H := Model.ClassMap.table h h.classMap_compValue (h.classMap_first.comp h h.classMap_domain)
  have eqv : (fun x => h.compose (f x) (g x)) = (fun p => h.table h.compValue h.classMap_compValue p (h.domain (h.first p))) ∘ (fun x => h.opair (f x) (g x)) := by
    funext x
    simp [compose,Function.comp]
  exact eqv ▸ (hf.pair h hg).comp h H

theorem compose_value {X Y f g x : M} (hf : IsFunction r X Y f) (hx : r x X) :
    h.value (h.compose f g) x = h.value g (h.value f x) := by
  have H : r x (h.domain f) := h.domain_of_function hf ▸ hx
  simp [compose,h.table_val _ _ _ _ H,compValue]

theorem compose_function {X Y Z f g : M} (hf : IsFunction r X Y f) (hg : IsFunction r Y Z g) : IsFunction r X Z (h.compose f g) := by
  obtain ⟨_,ht,_⟩ := h.table_function h.classMap_compValue (h.opair f g) (h.domain f)
  rw [h.domain_of_function hf] at ht
  have eqv : h.compose f g = h.table h.compValue h.classMap_compValue (h.opair f g) X := by rw [compose,h.domain_of_function hf]
  rw [← eqv] at ht
  exact h.IsFunction_of_values ht (fun x hx => h.compose_value hf hx ▸ h.value_mem hg (h.value_mem hf hx))

end
end Model

namespace InternalModule
variable {R : RingFields M} {X Y Z : Fields M}
theorem Linear.identity (X : Fields M) (src : RightModule h R X) : Linear h (R 0) X X (h.identity (X 0)) := by
  refine ⟨h.identity_function _,fun x hx y hy => ?_,fun a ha x hx => ?_⟩
  · rw [h.identity_value (h.bin_mem src.add_func hx hy),h.identity_value hx,h.identity_value hy]
  · rw [h.identity_value (h.bin_mem src.smul_func ha hx),h.identity_value hx]

theorem Linear.compose {f g : M} (src : RightModule h R X) (hf : Linear h (R 0) X Y f) (hg : Linear h (R 0) Y Z g) :
    Linear h (R 0) X Z (h.compose f g) := by
  refine ⟨h.compose_function hf.func hg.func,fun x hx y hy => ?_,fun a ha x hx => ?_⟩
  · rw [h.compose_value hf.func (h.bin_mem src.add_func hx hy),h.compose_value hf.func hx,h.compose_value hf.func hy,
      hf.map_add _ hx _ hy,hg.map_add _ (h.value_mem hf.func hx) _ (h.value_mem hf.func hy)]
  · rw [h.compose_value hf.func (h.bin_mem src.smul_func ha hx),h.compose_value hf.func hx,
      hf.map_smul _ ha _ hx,hg.map_smul _ ha _ (h.value_mem hf.func hx)]

structure ExactSequence (R : M) (X Y Z : Fields M) (j p : M) : Prop where
  left : Linear h R X Y j
  right : Linear h R Y Z p
  injective : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value j x = h.value j y → x = y
  surjective : ∀ z, r z (Z 0) → ∃ y, r y (Y 0) ∧ h.value p y = z
  exact : ∀ y, r y (Y 0) → (h.value p y = Z 1 ↔ ∃ x, r x (X 0) ∧ h.value j x = y)

open AlgebraFormula
variable {k : ℕ} (K : Fin k → Set M)
@[simp] theorem interpret_shortExact (ρ : ℕ → M) : shortExact.interpret h K ρ ↔
    ExactSequence h (ρ 0) ![ρ 1,ρ 2,ρ 3,ρ 4] ![ρ 5,ρ 6,ρ 7,ρ 8] ![ρ 9,ρ 10,ρ 11,ρ 12] (ρ 13) (ρ 14) := by
  simp [shortExact,conjunction,forallIn,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.interpret_call,bin,var,
    SetTerm.interpret,Function.update]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun H => ⟨H.left,H.right,H.injective,H.surjective,H.exact⟩⟩

private theorem eta4 (X : Fields M) : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl

theorem shortExact_iff (C : Fin 2 → Set M) {j p : M} : ShortExact h C R X Y Z j p ↔ ExactSequence h (R 0) X Y Z j p := by
  unfold ShortExact evaluate
  rw [interpret_shortExact]
  change ExactSequence h (R 0) ![X 0,X 1,X 2,X 3] ![Y 0,Y 1,Y 2,Y 3] ![Z 0,Z 1,Z 2,Z 3] j p ↔ _
  rw [eta4,eta4,eta4]

theorem hasSection_iff (C : Fin 2 → Set M) {p : M} :
    HasSection h C R Y Z p ↔ ∃ f, Linear h (R 0) Z Y f ∧ ∀ x, r x (Z 0) → h.value p (h.value f x) = x := by
  simp [HasSection,evaluate,hasSection,toList,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,var,SetTerm.interpret,Function.update,eta4]

end InternalModule
end Cotorsion.GBC
