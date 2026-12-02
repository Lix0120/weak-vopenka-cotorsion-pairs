import WvpCpc.GBC.InverseLimits

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

namespace Model
variable (h : Model r classes)
noncomputable section

def bin (o a b : M) := h.value (h.value o a) b

theorem bin_mem {X Y Z o x y : M} (ho : IsFunction r X (h.functions Y Z) o)
    (hx : r x X) (hy : r y Y) : r (h.bin o x y) Z := h.value_mem (h.mem_functions.1 (h.value_mem ho hx)) hy

/-- Currying an elementary relation with a unique value in Z gives a set of sets of ordered pairs. -/
theorem binary_of_elementary {k n : ℕ} (p : Elementary k (n+3)) (K : Fin k → Set M) (hK : ∀ i, K i ∈ classes)
    (v : Fin n → M) (X Y Z : M) (Q : M → M → M → Prop)
    (he : ∀ x y z, p.realize r K (Fin.cons z (Fin.cons y (Fin.cons x v))) ↔ Q x y z)
    (ht : ∀ x, r x X → ∀ y, r y Y → ∃! z, r z Z ∧ Q x y z) :
    ∃ o, IsFunction r X (h.functions Y Z) o ∧ ∀ x, r x X → ∀ y, r y Y → Q x y (h.bin o x y) := by
  let Inner (x f : M) := ∀ y, r y Y → Q x y (h.value f y)
  have point (x : M) (hx : r x X) : ∃! f, r f (h.functions Y Z) ∧ Inner x f := by
    have hf := h.elementary_graph p K hK (Fin.cons x v)
    simp_rw [he] at hf
    obtain ⟨f,htf,hef⟩ := h.map_of_relation Y Z hf (ht x hx)
    exact ⟨f,⟨h.mem_functions.2 htf,hef⟩,fun t H => h.function_ext (h.mem_functions.1 H.1) htf
      (fun y hy => (ht x hx y hy).unique ⟨h.value_mem (h.mem_functions.1 H.1) hy,H.2 y hy⟩ ⟨h.value_mem htf hy,hef y hy⟩)⟩
  let σ : Fin (n+3) → Fin (n+5) := Fin.cons 0 (Fin.cons 1 (Fin.cons 3 fun i => i.succ.succ.succ.succ.succ))
  let q : Elementary k (n+3) := .all ((Elementary.mem 0 3).imp (.ex ((Elementary.valueOf 2 1 0).conj (p.rename σ))))
  have ev (x y z f : M) : Fin.cons z (Fin.cons y (Fin.cons f (Fin.cons x (Fin.cons Y v)))) ∘ σ = Fin.cons z (Fin.cons y (Fin.cons x v)) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun a => ?_) l) j) i <;> rfl
  have eqv (x f : M) : q.realize r K (Fin.cons f (Fin.cons x (Fin.cons Y v))) ↔ Inner x f := by
    simp only [q,Elementary.realize,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_valueOf,Elementary.realize_rename,ev,he,h.valueOf_iff]
    change (∀ y, r y Y → ∃ z, z = h.value f y ∧ Q x y z) ↔ _
    simp [Inner]
  have hq := h.elementary_graph q K hK (Fin.cons Y v)
  simp_rw [eqv] at hq
  exact h.map_of_relation X (h.functions Y Z) hq point

/-- An internal family of coordinate values gives a section under the membership and compatibility equations. -/
theorem section_of_term {n : ℕ} (t : Expr (Fin (n+1))) (v : Fin n → M) {I U E P : M}
    (ht : ∀ i, r i I → r (SetTerm.interpret h t (Fin.cons i v)) (h.value U i))
    (he : ∀ i, r i I → ∀ j, r j I → r (h.opair i j) E →
      h.value (h.value P (h.opair i j)) (SetTerm.interpret h t (Fin.cons j v)) = SetTerm.interpret h t (Fin.cons i v)) :
    ∃! s, r s (h.sections I U E P) ∧ ∀ i, r i I → h.value s i = SetTerm.interpret h t (Fin.cons i v) := by
  obtain ⟨s,hs,es⟩ := h.map_of_term t v I (h.familyUnion U) (fun i hi => h.mem_familyUnion (ht i hi))
  have H : r s (h.sections I U E P) := h.mem_sections.2 ⟨hs,fun i hi => es i hi ▸ ht i hi,
    fun i hi j hj e => by rw [es i hi,es j hj]; exact he i hi j hj e⟩
  exact ⟨s,⟨H,es⟩,fun z hz => h.section_ext hz.1 H (fun i hi => (hz.2 i hi).trans (es i hi).symm)⟩

/-- A pointwise operation on compatible sections, with two arguments in arbitrary internal sets. -/
theorem binary_sections {n : ℕ} (t : Expr (Fin (n+3))) (v : Fin n → M) (X Y I U E P : M)
    (ht : ∀ x, r x X → ∀ y, r y Y → ∀ i, r i I → r (SetTerm.interpret h t (Fin.cons i (Fin.cons y (Fin.cons x v)))) (h.value U i))
    (he : ∀ x, r x X → ∀ y, r y Y → ∀ i, r i I → ∀ j, r j I → r (h.opair i j) E →
      h.value (h.value P (h.opair i j)) (SetTerm.interpret h t (Fin.cons j (Fin.cons y (Fin.cons x v)))) =
        SetTerm.interpret h t (Fin.cons i (Fin.cons y (Fin.cons x v)))) :
    ∃ o, IsFunction r X (h.functions Y (h.sections I U E P)) o ∧ ∀ x, r x X → ∀ y, r y Y → ∀ i, r i I →
      h.value (h.bin o x y) i = SetTerm.interpret h t (Fin.cons i (Fin.cons y (Fin.cons x v))) := by
  let σ : Fin (n+3) → Fin (n+6) := Fin.cons 1 (Fin.cons 3 (Fin.cons 4 fun i => i.succ.succ.succ.succ.succ.succ))
  let p : Elementary 0 (n+4) := .all ((Elementary.mem 0 4).imp (.ex ((Elementary.valueOf 2 1 0).conj (SetTerm.formula t σ 0))))
  have ev (x y z i a : M) : Fin.cons a (Fin.cons i (Fin.cons z (Fin.cons y (Fin.cons x (Fin.cons I v))))) ∘ σ =
      Fin.cons i (Fin.cons y (Fin.cons x v)) := by
    funext l
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun a => ?_) l) j) l <;> rfl
  apply h.binary_of_elementary p Fin.elim0 (fun i => Fin.elim0 i) (Fin.cons I v) X Y (h.sections I U E P)
    (fun x y z => ∀ i, r i I → h.value z i = SetTerm.interpret h t (Fin.cons i (Fin.cons y (Fin.cons x v))))
  · intro x y z
    simp only [p,Elementary.realize,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_valueOf,h.valueOf_iff,SetTerm.realize_formula h,ev]
    change (∀ i, r i I → ∃ a, a = h.value z i ∧ a = _) ↔ _
    simp
  · intro x hx y hy
    exact h.section_of_term t (Fin.cons y (Fin.cons x v)) (ht x hx y hy) (he x hx y hy)

end
end Model
end Cotorsion.GBC
