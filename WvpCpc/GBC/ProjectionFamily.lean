import WvpCpc.GBC.InverseLimits

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

theorem IsFunction_mono {X Y Z f : M} (hf : IsFunction r X Y f) (hs : SubsetOf r Y Z) : IsFunction r X Z f :=
  ⟨fun p hp => by obtain ⟨x,y,hx,hy,he⟩ := hf.1 p hp; exact ⟨x,y,hx,hs _ hy,he⟩,hf.2⟩

theorem IsFunction_of_values {X Y Z f : M} (hf : IsFunction r X Y f) (hs : ∀ x, r x X → r (h.value f x) Z) :
    IsFunction r X Z f :=
  ⟨fun p hp => by
    obtain ⟨x,y,hx,_,he⟩ := hf.1 p hp
    exact ⟨x,y,hx,(h.value_eq_of_entry hf hx ⟨p,hp,he⟩) ▸ hs x hx,he⟩,hf.2⟩

/-- All limit projections form a single set-indexed family in the model. -/
theorem exists_projectionFamily (I U E P : M) :
    ∃ F, IsFunction r I (h.functions (h.sections I U E P) (h.familyUnion U)) F ∧
      h.IsSetCone I U E P (h.sections I U E P) F ∧
      ∀ i, r i I → ∀ x, r x (h.sections I U E P) → h.value (h.value F i) x = h.value x i := by
  let X := h.sections I U E P
  let Q (i f : M) := ∀ x, r x X → h.value f x = h.value x i
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .allIn 3 (v 2) (.eq (.app (v 0) (v 3)) (.app (v 3) (v 1)))
  let σ : ℕ → Expr (Fin 3) := fun i => .var (match i with | 0 => 0 | 1 => 1 | _ => 2)
  have hQ : {z | ∃ i f, z = h.opair i f ∧ Q i f} ∈ classes := by
    apply h.graph_of_formula p Fin.elim0 (fun i => Fin.elim0 i) σ ![X]
    intro i f
    rfl
  obtain ⟨F,hF,hv⟩ := h.map_of_relation I (h.functions X (h.familyUnion U)) hQ (fun i hi => by
    obtain ⟨f,hf,he⟩ := h.exists_projection (U:=U) (E:=E) (P:=P) hi
    have hf' := IsFunction_mono hf (fun _ hx => h.mem_familyUnion hx)
    exact ⟨f,⟨h.mem_functions.2 hf',he⟩,fun y hy => h.function_ext (h.mem_functions.1 hy.1) hf'
      (fun x hx => (hy.2 x hx).trans (he x hx).symm)⟩)
  refine ⟨F,hF,⟨fun i hi => ?_,fun i hi j hj e x hx => ?_⟩,hv⟩
  · exact h.IsFunction_of_values (h.mem_functions.1 (h.value_mem hF hi)) (fun x hx => hv i hi x hx ▸ (h.mem_sections.1 hx).2.1 i hi)
  · rw [hv i hi x hx,hv j hj x hx]
    exact (h.mem_sections.1 hx).2.2 i hi j hj e

end Cotorsion.GBC.Model
