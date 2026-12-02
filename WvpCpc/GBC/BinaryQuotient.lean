import WvpCpc.GBC.QuotientSets

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

/-- A binary operation compatible with three surjections descends to the quotient carriers. -/
theorem binary_desc {X X' Y Y' Z Z' f g k o : M}
    (hf : IsFunction r X X' f) (sf : ∀ x, r x X' → ∃ a, r a X ∧ h.value f a = x)
    (hg : IsFunction r Y Y' g) (sg : ∀ y, r y Y' → ∃ b, r b Y ∧ h.value g b = y)
    (hk : IsFunction r Z Z' k) (ho : IsFunction r X (h.functions Y Z) o)
    (resp : ∀ a, r a X → ∀ b, r b Y → ∀ c, r c X → ∀ d, r d Y → h.value f a = h.value f c → h.value g b = h.value g d →
      h.value k (h.bin o a b) = h.value k (h.bin o c d)) :
    ∃ t, IsFunction r X' (h.functions Y' Z') t ∧ ∀ a, r a X → ∀ b, r b Y →
      h.bin t (h.value f a) (h.value g b) = h.value k (h.bin o a b) := by
  let Q (x y z : M) := ∃ a, r a X ∧ ∃ b, r b Y ∧ h.value f a = x ∧ h.value g b = y ∧ z = h.value k (h.bin o a b)
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .exIn 9 (v 3) (.exIn 10 (v 4) (AlgebraFormula.conjunction [
    .eq (.app (v 5) (v 9)) (v 2),.eq (.app (v 6) (v 10)) (v 1),
    .eq (v 0) (.app (v 7) (.app (.app (v 8) (v 9)) (v 10)))]))
  let σ : ℕ → Expr (Fin 9) := fun i => .var (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 | _ => 8)
  have eqv (x y z : M) : (p.compile σ).realize r Fin.elim0 (Fin.cons z (Fin.cons y (Fin.cons x ![X,Y,f,g,k,o]))) ↔ Q x y z := by
    rw [SetFormula.realize_compile h]
    simp [p,SetFormula.interpret,SetFormula.exIn,AlgebraFormula.conjunction,v,σ,SetTerm.interpret,Function.update,Q,Model.bin]
    rfl
  obtain ⟨t,ht,et⟩ := h.binary_of_elementary (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![X,Y,f,g,k,o] X' Y' Z' Q eqv (fun x hx y hy => by
    obtain ⟨a,ha,rfl⟩ := sf x hx
    obtain ⟨b,hb,rfl⟩ := sg y hy
    refine ⟨_,⟨h.value_mem hk (h.bin_mem ho ha hb),a,ha,b,hb,rfl,rfl,rfl⟩,?_⟩
    rintro _ ⟨_,c,hc,d,hd,ec,ed,rfl⟩
    exact resp _ hc _ hd _ ha _ hb ec ed)
  refine ⟨t,ht,fun a ha b hb => ?_⟩
  obtain ⟨c,hc,d,hd,ec,ed,ez⟩ := et _ (h.value_mem hf ha) _ (h.value_mem hg hb)
  exact ez.trans (resp _ hc _ hd _ ha _ hb ec ed)

end
end Cotorsion.GBC.Model
