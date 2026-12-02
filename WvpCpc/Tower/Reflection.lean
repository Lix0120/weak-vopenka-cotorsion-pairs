import WvpCpc.Tower.Graph

namespace Cotorsion.InverseSystem
open Order
universe u v w
variable {S : Type v} [Ring S] {A B : Ordinal.{u} → Type w}
  [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)]
  [∀ α, AddCommGroup (B α)] [∀ α, Module S (B α)]

/-- The section in Theorem 1.1 (1) ⇒ (2) from the map into the reflected tower.
The identifications e cover the stages through κ+1; j fixes the stage maps below κ. -/
theorem section_of_reflection (T : InverseSystem S A) (U : InverseSystem S B) (κ : Ordinal.{u})
    (cont : Function.Injective (T.toLimit κ)) (j : Ordinal.{u} →o Ordinal.{u})
    (hκ : succ κ ≤ j κ) (fixed : ∀ α < κ, j α = α)
    (J : ∀ α, A α →ₗ[S] B (j α))
    (nat : ∀ {α β : Ordinal.{u}} (h : α ≤ β) (x : A β),
      U.map (j.monotone h) (J β x) = J α (T.map h x))
    (e : (α : Set.Iic (succ κ)) → B α.val ≃ₗ[S] A α.val)
    (et : ∀ (α β : Set.Iic (succ κ)) (h : α.val ≤ β.val) (x : B β.val),
      T.map h (e β x) = e α (U.map h x))
    (eJ : ∀ (α : Ordinal.{u}) (h : α < κ) (x : A α),
      e ⟨α,h.le.trans (le_succ κ)⟩ (U.map (fixed α h).ge (J α x)) = x) :
    ∃ s : A κ →ₗ[S] A (succ κ), (T.map (le_succ κ)).comp s = LinearMap.id := by
  let s := (e ⟨succ κ,le_refl (succ κ)⟩).toLinearMap.comp ((U.map hκ).comp (J κ))
  refine ⟨s,LinearMap.ext fun x => cont ?_⟩
  apply Subtype.ext
  funext ξ
  let i : Set.Iic (succ κ) := ⟨ξ.val,ξ.prop.le.trans (le_succ κ)⟩
  change T.map ξ.prop.le (T.map (le_succ κ) (e ⟨succ κ,le_refl (succ κ)⟩ (U.map hκ (J κ x)))) =
    T.map ξ.prop.le x
  calc
    _ = T.map i.prop (e ⟨succ κ,le_refl (succ κ)⟩ (U.map hκ (J κ x))) :=
      DFunLike.congr_fun (T.map_comp ξ.prop.le (le_succ κ)) _
    _ = e i (U.map i.prop (U.map hκ (J κ x))) := et i ⟨succ κ,le_refl (succ κ)⟩ i.prop _
    _ = e i (U.map (i.prop.trans hκ) (J κ x)) :=
      congrArg (e i) (DFunLike.congr_fun (U.map_comp i.prop hκ) _)
    _ = e i (U.map (fixed ξ.val ξ.prop).ge (U.map (j.monotone ξ.prop.le) (J κ x))) :=
      congrArg (e i) (DFunLike.congr_fun (U.map_comp _ _) _).symm
    _ = T.map ξ.prop.le x := by rw [nat]; exact eJ ξ.val ξ.prop _

end Cotorsion.InverseSystem
