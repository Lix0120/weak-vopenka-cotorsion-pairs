import WvpCpc.GBC.BinaryFunctions

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
variable (h : Model r classes)

/-- The abelian group equations on an internal carrier. -/
structure Additive (U z a : M) : Prop where
  zero_mem : r z U
  add_func : IsFunction r U (h.functions U U) a
  assoc : ∀ x, r x U → ∀ y, r y U → ∀ t, r t U → h.bin a (h.bin a x y) t = h.bin a x (h.bin a y t)
  zero_add : ∀ x, r x U → h.bin a z x = x
  inverse : ∀ x, r x U → ∃ y, r y U ∧ h.bin a y x = z
  comm : ∀ x, r x U → ∀ y, r y U → h.bin a x y = h.bin a y x

structure RingAxioms (R : RingFields M) extends Additive h (R 0) (R 1) (R 3) : Prop where
  one_mem : r (R 2) (R 0)
  mul_func : IsFunction r (R 0) (h.functions (R 0) (R 0)) (R 4)
  mul_assoc : ∀ x, r x (R 0) → ∀ y, r y (R 0) → ∀ z, r z (R 0) →
    h.bin (R 4) (h.bin (R 4) x y) z = h.bin (R 4) x (h.bin (R 4) y z)
  one_mul : ∀ x, r x (R 0) → h.bin (R 4) (R 2) x = x
  mul_one : ∀ x, r x (R 0) → h.bin (R 4) x (R 2) = x
  left_distrib : ∀ x, r x (R 0) → ∀ y, r y (R 0) → ∀ z, r z (R 0) →
    h.bin (R 4) x (h.bin (R 3) y z) = h.bin (R 3) (h.bin (R 4) x y) (h.bin (R 4) x z)
  right_distrib : ∀ x, r x (R 0) → ∀ y, r y (R 0) → ∀ z, r z (R 0) →
    h.bin (R 4) (h.bin (R 3) x y) z = h.bin (R 3) (h.bin (R 4) x z) (h.bin (R 4) y z)

structure RightModule (R : RingFields M) (X : Fields M) extends Additive h (X 0) (X 1) (X 2) : Prop where
  smul_func : IsFunction r (R 0) (h.functions (X 0) (X 0)) (X 3)
  one_smul : ∀ x, r x (X 0) → h.bin (X 3) (R 2) x = x
  mul_smul : ∀ a, r a (R 0) → ∀ b, r b (R 0) → ∀ x, r x (X 0) →
    h.bin (X 3) (h.bin (R 4) b a) x = h.bin (X 3) a (h.bin (X 3) b x)
  smul_add : ∀ a, r a (R 0) → ∀ x, r x (X 0) → ∀ y, r y (X 0) →
    h.bin (X 3) a (h.bin (X 2) x y) = h.bin (X 2) (h.bin (X 3) a x) (h.bin (X 3) a y)
  smul_zero : ∀ a, r a (R 0) → h.bin (X 3) a (X 1) = X 1
  add_smul : ∀ a, r a (R 0) → ∀ b, r b (R 0) → ∀ x, r x (X 0) →
    h.bin (X 3) (h.bin (R 3) a b) x = h.bin (X 2) (h.bin (X 3) a x) (h.bin (X 3) b x)
  zero_smul : ∀ x, r x (X 0) → h.bin (X 3) (R 1) x = X 1

structure Linear (R : M) (X Y : Fields M) (f : M) : Prop where
  func : IsFunction r (X 0) (Y 0) f
  map_add : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value f (h.bin (X 2) x y) =
    h.bin (Y 2) (h.value f x) (h.value f y)
  map_smul : ∀ a, r a R → ∀ x, r x (X 0) → h.value f (h.bin (X 3) a x) = h.bin (Y 3) a (h.value f x)

open AlgebraFormula
variable {k : ℕ} (K : Fin k → Set M) (ρ : ℕ → M)
@[simp] theorem interpret_binary : binaryFunction.interpret h K ρ ↔ IsFunction r (ρ 0) (h.functions (ρ 1) (ρ 2)) (ρ 3) := by
  simp [binaryFunction,functionTo,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.call,
    SetTerm.interpret,var,Function.update,IsFunction,h.ordered_iff,h.graphEntry_iff,ExistsUnique,h.mem_functions]

@[simp] theorem interpret_additive : additive.interpret h K ρ ↔ Additive h (ρ 0) (ρ 1) (ρ 2) := by
  simp [additive,conjunction,forallIn,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.call,bin,var,
    SetTerm.interpret,Model.bin,Function.update]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun H => ⟨H.zero_mem,H.add_func,H.assoc,H.zero_add,H.inverse,H.comm⟩⟩

@[simp] theorem interpret_ring : ring.interpret h K ρ ↔ RingAxioms h ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4] := by
  simp [ring,conjunction,SetFormula.allIn,SetFormula.interpret,SetFormula.call,bin,var,
    SetTerm.interpret,Model.bin,Function.update]
  exact ⟨fun ⟨a,b,c,d,e,f,g,i⟩ => ⟨a,b,c,d,e,f,g,i⟩,fun H =>
    ⟨H.toAdditive,H.one_mem,H.mul_func,H.mul_assoc,H.one_mul,H.mul_one,H.left_distrib,H.right_distrib⟩⟩

@[simp] theorem interpret_rightModule : rightModule.interpret h K ρ ↔ RightModule h ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4] ![ρ 5,ρ 6,ρ 7,ρ 8] := by
  simp [rightModule,conjunction,forallIn,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.call,bin,var,
    SetTerm.interpret,Model.bin,Function.update]
  exact ⟨fun ⟨a,b,c,d,e,f,g,i⟩ => ⟨a,b,c,d,e,f,g,i⟩,fun H =>
    ⟨H.toAdditive,H.smul_func,H.one_smul,H.mul_smul,H.smul_add,H.smul_zero,H.add_smul,H.zero_smul⟩⟩

theorem isModule_iff_rightModule (C : Fin 2 → Set M) (R : RingFields M) (X : Fields M) :
    IsModule h C R X ↔ RightModule h R X := by
  unfold IsModule evaluate
  rw [interpret_rightModule]
  have rEq : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl
  have xEq : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl
  change RightModule h ![R 0,R 1,R 2,R 3,R 4] ![X 0,X 1,X 2,X 3] ↔ _
  rw [rEq,xEq]

@[simp] theorem interpret_linear : linear.interpret h K ρ ↔ Linear h (ρ 0) ![ρ 1,ρ 2,ρ 3,ρ 4] ![ρ 5,ρ 6,ρ 7,ρ 8] (ρ 9) := by
  simp [linear,conjunction,forallIn,SetFormula.allIn,SetFormula.interpret,SetFormula.call,bin,var,
    SetTerm.interpret,Model.bin,Function.update]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun H => ⟨H.func,H.map_add,H.map_smul⟩⟩

namespace Additive
variable {h} {U z a : M} (A : Additive h U z a)

include A in
theorem inverse_unique {x y t : M} (hx : r x U) (hy : r y U) (ht : r t U) (ey : h.bin a y x = z) (et : h.bin a t x = z) : y = t :=
  calc
    y = h.bin a z y := (A.zero_add y hy).symm
    _ = h.bin a (h.bin a t x) y := by rw [et]
    _ = h.bin a t (h.bin a x y) := A.assoc t ht x hx y hy
    _ = h.bin a t z := by rw [A.comm x hx y hy,ey]
    _ = t := by rw [A.comm t ht z A.zero_mem,A.zero_add t ht]

include A in
theorem cancel_idempotent {x : M} (hx : r x U) (e : h.bin a x x = x) : x = z := by
  obtain ⟨y,hy,ey⟩ := A.inverse x hx
  calc
    x = h.bin a z x := (A.zero_add x hx).symm
    _ = h.bin a (h.bin a y x) x := by rw [ey]
    _ = h.bin a y (h.bin a x x) := A.assoc y hy x hx x hx
    _ = z := by rw [e,ey]

end Additive

theorem Linear.map_zero {R : RingFields M} {X Y : Fields M} {f : M} (lin : Linear h (R 0) X Y f)
    (src : RightModule h R X) (tgt : RightModule h R Y) : h.value f (X 1) = Y 1 := by
  apply tgt.cancel_idempotent (h.value_mem lin.func src.zero_mem)
  rw [← lin.map_add _ src.zero_mem _ src.zero_mem,src.zero_add _ src.zero_mem]

end Cotorsion.GBC.InternalModule
