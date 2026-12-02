import WvpCpc.Generic.Hull

namespace Cotorsion.Generic
open Cardinal Set Function
universe u
noncomputable section

structure Operation (Ω : Type u) where
  apply : Ω → Ω → Set Ω
  countable : ∀ x y, (apply x y).Countable

namespace Operation
variable {Ω I J : Type u}

def binary (e : I ↪ Ω) (d : J ↪ Ω) (f : I → J → Set Ω) (c : ∀ i j, (f i j).Countable) : Operation Ω := by
  classical
  let g (x y : Ω) := if h : x ∈ range e then if l : y ∈ range d then f h.choose l.choose else ∅ else ∅
  exact ⟨g,fun x y => by dsimp [g]; split_ifs <;> first | apply c | exact countable_empty⟩

theorem binary_apply (e : I ↪ Ω) (d : J ↪ Ω) (f : I → J → Set Ω) (c) (i : I) (j : J) :
    (binary e d f c).apply (e i) (d j) = f i j := by
  classical
  dsimp only [binary]
  rw [dif_pos (show e i ∈ range e from mem_range_self i),dif_pos (show d j ∈ range d from mem_range_self j)]
  rw [e.injective (show e i ∈ range e from mem_range_self i).choose_spec,d.injective (show d j ∈ range d from mem_range_self j).choose_spec]

def pair (e : I ↪ Ω) (d : J ↪ Ω) (f : I → J → Ω) : Operation Ω :=
  binary e d (fun i j => {f i j}) (fun _ _ => countable_singleton _)

def unary (e : I ↪ Ω) (f : I → Ω) : Operation Ω := pair e e (fun i _ => f i)

def partialPair (e : I ↪ Ω) (d : J ↪ Ω) (f : I → J → Option Ω) : Operation Ω :=
  binary e d (fun i j => {x | f i j = some x}) (fun i j => by
    cases h : f i j with | none => simp [h] | some a => simp [h,eq_comm (a := a)])

theorem mem_pair (N : Set Ω) (e : I ↪ Ω) (d : J ↪ Ω) (f : I → J → Ω)
    (cl : ∀ x ∈ N, ∀ y ∈ N, (pair e d f).apply x y ⊆ N) (i : I) (hi : e i ∈ N) (j : J) (hj : d j ∈ N) :
    f i j ∈ N := by
  apply cl _ hi _ hj
  rw [pair,binary_apply]
  exact mem_singleton _

theorem mem_unary (N : Set Ω) (e : I ↪ Ω) (f : I → Ω)
    (cl : ∀ x ∈ N, ∀ y ∈ N, (unary e f).apply x y ⊆ N) (i : I) (hi : e i ∈ N) : f i ∈ N :=
  mem_pair N e e _ cl i hi i hi

theorem mem_partialPair (N : Set Ω) (e : I ↪ Ω) (d : J ↪ Ω) (f : I → J → Option Ω)
    (cl : ∀ x ∈ N, ∀ y ∈ N, (partialPair e d f).apply x y ⊆ N) (i : I) (hi : e i ∈ N) (j : J) (hj : d j ∈ N)
    {z : Ω} (hz : f i j = some z) : z ∈ N := by
  apply cl _ hi _ hj
  rw [partialPair,binary_apply]
  exact hz

end Operation

theorem exists_closed {D Ω : Type u} [Preorder D] (index : D ↪ Ω) (start : D)
    (upper : ∀ s : Set D, #s ≤ ℵ₁ → ∃ d, ∀ j ∈ s, j ≤ d) (ops : Finset (Operation Ω)) :
    ∃ N : Set Ω, index start ∈ N ∧ (∀ r ∈ ops, ∀ x ∈ N, ∀ y ∈ N,r.apply x y ⊆ N) ∧
      (∃ A : D, ∀ i, index i ∈ N → i ≤ A) ∧
      (∀ f : ℕ → D, (∀ n, index (f n) ∈ N) → ∃ d, index d ∈ N ∧ ∀ n, f n ≤ d) := by
  obtain ⟨N,hi,close,hA,hω⟩ := exists_hull index start upper
    (fun x y => ⋃ r : ops,r.val.apply x y) (fun x y => countable_iUnion (fun r => r.val.countable x y))
  exact ⟨N,hi,fun r hr x hx y hy z hz => close x hx y hy (mem_iUnion.mpr ⟨⟨r,hr⟩,hz⟩),hA,hω⟩

end
end Cotorsion.Generic
