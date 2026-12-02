import WvpCpc.GBC.SetFunctions

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

namespace Elementary
variable {k n m : ℕ}
def rename : {n m : ℕ} → Elementary k n → (Fin n → Fin m) → Elementary k m
  | _,_,.falsum,_ => .falsum
  | _,_,.eq i j,f => .eq (f i) (f j)
  | _,_,.mem i j,f => .mem (f i) (f j)
  | _,_,.pred i j,f => .pred i (f j)
  | _,_,.imp p q,f => .imp (rename p f) (rename q f)
  | _,_,.all p,f => .all (rename p (Fin.cons 0 (fun i => (f i).succ)))

theorem realize_rename (p : Elementary k n) (f : Fin n → Fin m) (K : Fin k → Set M) (v : Fin m → M) :
    (p.rename f).realize r K v ↔ p.realize r K (v ∘ f) := by
  induction p generalizing m with
  | falsum | eq | mem | pred => rfl
  | imp p q hp hq => simp only [rename,realize,hp,hq]
  | all p hp =>
    simp only [rename,realize,hp]
    have e (x : M) : Fin.cons x v ∘ Fin.cons 0 (fun i => (f i).succ) = Fin.cons x (v ∘ f) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp]
    simp_rw [e]

end Elementary

namespace Model
variable (h : Model r classes)
noncomputable section
include h in
/-- The graph of an elementary relation with set and class parameters is a class. -/
theorem elementary_graph {k n : ℕ} (p : Elementary k (n+2)) (K : Fin k → Set M) (hK : ∀ i,K i ∈ classes)
    (v : Fin n → M) :
    {z | ∃ x y, z = h.opair x y ∧ p.realize r K (Fin.cons y (Fin.cons x v))} ∈ classes := by
  let f : Fin (n+2) → Fin (n+3) := Fin.cons 0 (Fin.cons 1 (fun i => i.succ.succ.succ))
  let q : Elementary k (n+1) := .ex (.ex ((Elementary.ordered 1 0 (Fin.succ (Fin.succ 0))).conj (p.rename f)))
  have eqv (x y z : M) : Fin.cons y (Fin.cons x (Fin.cons z v)) ∘ f = Fin.cons y (Fin.cons x v) := by
    funext j
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => ?_) i) j <;> simp [f,Function.comp]
  have e : q.classOf r K v = {z | ∃ x y, z = h.opair x y ∧ p.realize r K (Fin.cons y (Fin.cons x v))} := by
    ext z
    simp [q,Elementary.classOf,h.ordered_iff,Elementary.realize_rename,eqv]
    rfl
  exact e ▸ h.comprehension q K hK v

theorem graph_of_formula {k n : ℕ} (p : SetFormula k) (K : Fin k → Set M) (hK : ∀ i,K i ∈ classes)
    (σ : ℕ → Expr (Fin (n+2))) (v : Fin n → M) (Q : M → M → Prop)
    (he : ∀ x y, p.interpret h K (fun i => SetTerm.interpret h (σ i) (Fin.cons y (Fin.cons x v))) ↔ Q x y) :
    {z | ∃ x y, z = h.opair x y ∧ Q x y} ∈ classes := by
  have H := h.elementary_graph (p.compile σ) K hK v
  simp_rw [SetFormula.realize_compile h,he] at H
  exact H

/-- An internal elementary graph with a unique value in the codomain gives an internal function. -/
theorem map_of_relation {Q : M → M → Prop} (a b : M)
    (hq : {z | ∃ x y, z = h.opair x y ∧ Q x y} ∈ classes)
    (hq' : ∀ x, r x a → ∃! y, r y b ∧ Q x y) :
    ∃ f, IsFunction r a b f ∧ ∀ x, r x a → Q x (h.value f x) := by
  obtain ⟨f,hf⟩ := h.separation _ hq (h.product a b)
  have entry (x y : M) : GraphEntry r f x y ↔ r x a ∧ r y b ∧ Q x y := by
    rw [h.graphEntry_iff,hf,h.pair_mem_product]
    constructor
    · rintro ⟨⟨hx,hy⟩,a',b',e,hQ⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj e
      exact ⟨hx,hy,hQ⟩
    · rintro ⟨hx,hy,hQ⟩
      exact ⟨⟨hx,hy⟩,x,y,rfl,hQ⟩
  have H : IsFunction r a b f := by
    refine ⟨fun z hz => ?_,fun x hx => ?_⟩
    · obtain ⟨i,hi,y,hy,ez⟩ := h.mem_product.1 ((hf z).1 hz).1
      exact ⟨i,y,hi,hy,h.ordered_iff.2 ez⟩
    · obtain ⟨y,hy,uniq⟩ := hq' x hx
      exact ⟨y,(entry x y).2 ⟨hx,hy⟩,fun t ht => uniq t ((entry x t).1 ht).2⟩
  exact ⟨f,H,fun x hx => ((entry x _).1 (h.entry_value H hx)).2.2⟩

/-- A bounded set term with set parameters gives a set function. -/
theorem map_of_term {n : ℕ} (t : Expr (Fin (n+1))) (v : Fin n → M) (a b : M)
    (hb : ∀ x, r x a → r (SetTerm.interpret h t (Fin.cons x v)) b) :
    ∃ f, IsFunction r a b f ∧ ∀ x, r x a → h.value f x = SetTerm.interpret h t (Fin.cons x v) := by
  let p : Elementary 0 (n+2) := SetTerm.formula t Fin.succ 0
  have he (x y : M) : p.realize r Fin.elim0 (Fin.cons y (Fin.cons x v)) ↔ y = SetTerm.interpret h t (Fin.cons x v) := by
    simp [p,SetTerm.realize_formula h,Function.comp_def]
  have hq := h.elementary_graph p Fin.elim0 (fun i => Fin.elim0 i) v
  simp_rw [he] at hq
  exact h.map_of_relation a b hq (fun x hx => ⟨_,⟨hb x hx,rfl⟩,fun _ he => he.2⟩)

end
end Model
end Cotorsion.GBC
