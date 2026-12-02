import WvpCpc.Reflection.Relational
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic

namespace Cotorsion.ColoredGraph

open CategoryTheory
universe u

noncomputable def cycleLength (n : ℕ) := Nat.nth Nat.Prime n

theorem prime_length (n : ℕ) : (cycleLength n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n

theorem length_injective : Function.Injective cycleLength := (Nat.nth_strictMono Nat.infinite_setOf_prime).injective

instance (n : ℕ) : NeZero (cycleLength n) := ⟨(prime_length n).ne_zero⟩
instance (n : ℕ) : Nontrivial (ZMod (cycleLength n)) := ZMod.nontrivial_iff.mpr (prime_length n).ne_one

inductive VertexWithCycles (X : ColoredGraph.{u}) : Type u
  | data (a : X.Vertex)
  | cycle (n : ℕ) (j : ZMod (cycleLength n))

inductive CycleEdge (X : ColoredGraph.{u}) : VertexWithCycles X → VertexWithCycles X → Prop
  | graph {a b} (h : X.adj a b) : CycleEdge X (.data a) (.data b)
  | step (n : ℕ) (j : ZMod (cycleLength n)) : CycleEdge X (.cycle n j) (.cycle n (j+1))
  | bridge (n : ℕ) : CycleEdge X (.cycle 0 0) (.cycle (n+1) 0)
  | base (a : X.Vertex) : CycleEdge X (.data a) (.cycle 0 0)
  | label (a : X.Vertex) : CycleEdge X (.data a) (.cycle (X.color a + 1) 0)

def withCycles (X : ColoredGraph.{u}) : DirectedGraph.{u} :=
  ⟨VertexWithCycles X,⟨CycleEdge X⟩⟩

private def grade {X : ColoredGraph.{u}} : VertexWithCycles X → ℕ
  | .data x => (X.level x).val
  | .cycle 0 _ => 3
  | .cycle (_+1) _ => 4

private theorem grade_step {X : ColoredGraph.{u}} {v w : VertexWithCycles X} (h : CycleEdge X v w) :
    grade v ≤ grade w := by
  cases h with
  | graph h => exact (X.increasing h).le
  | step n j => cases n <;> exact le_rfl
  | bridge => exact (by decide : 3 ≤ 4)
  | base a => exact (X.level a).isLt.le
  | label a => exact (X.level a).isLt.le.trans (by decide : 3 ≤ 4)

private theorem cycle_of_equal {X : ColoredGraph.{u}} {v w : VertexWithCycles X}
    (h : CycleEdge X v w) (he : grade v = grade w) :
    ∃ n j, v = .cycle n j := by
  cases h with
  | graph h => exact ((X.increasing h).ne (Fin.ext he)).elim
  | step n j => exact ⟨n,j,rfl⟩
  | bridge => exact ⟨0,0,rfl⟩
  | base a => exact (Nat.ne_of_lt (X.level a).isLt he).elim
  | label a => exact (Nat.ne_of_lt ((X.level a).isLt.trans (by decide : 3 < 4)) he).elim

private theorem step_of_equal {X : ColoredGraph.{u}} {n : ℕ} {j : ZMod (cycleLength n)} {w : VertexWithCycles X}
    (h : CycleEdge X (.cycle n j) w) (he : grade (.cycle n j : VertexWithCycles X) = grade w) :
    w = .cycle n (j+1) := by
  cases h with
  | step => rfl
  | bridge => exact ((by decide : 3 ≠ 4) he).elim

private theorem cycle_inj {X : ColoredGraph.{u}} {n : ℕ} {i j : ZMod (cycleLength n)} :
    (VertexWithCycles.cycle n i : VertexWithCycles X) = .cycle n j → i = j := by rintro h; cases h; rfl

def action {X Y : ColoredGraph.{u}} (f : withCycles X ⟶ withCycles Y) :
    VertexWithCycles X → VertexWithCycles Y := (show (withCycles X).graph.Adj →r (withCycles Y).graph.Adj from f)

theorem action_edge {X Y : ColoredGraph.{u}} (f : withCycles X ⟶ withCycles Y) {a b : VertexWithCycles X}
    (h : CycleEdge X a b) : CycleEdge Y (action f a) (action f b) :=
  (show (withCycles X).graph.Adj →r (withCycles Y).graph.Adj from f).map_rel h

/-- The n-th prime cycle maps into the n-th cycle by a rotation. -/
theorem maps_cycle {X Y : ColoredGraph.{u}} (f : withCycles X ⟶ withCycles Y) (n : ℕ) :
    ∃ j : ZMod (cycleLength n), ∀ i : ZMod (cycleLength n), action f (.cycle n i) = .cycle n (j+i) := by
  let v (i : ZMod (cycleLength n)) := action f (.cycle n i)
  have step (i : ZMod (cycleLength n)) : CycleEdge Y (v i) (v (i+1)) := action_edge f (.step n i)
  have le (i : ZMod (cycleLength n)) (k : ℕ) : grade (v i) ≤ grade (v (i + k)) := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [Nat.cast_succ,← add_assoc] using ih.trans (grade_step (step (i+k)))
  have eqg (i : ZMod (cycleLength n)) : grade (v i) = grade (v (i+1)) := by
    apply le_antisymm (grade_step (step i))
    have h := le (i+1) (cycleLength n - 1)
    have he : (1 : ZMod (cycleLength n)) + (cycleLength n - 1 : ℕ) = 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le (prime_length n).one_le, ZMod.natCast_self]
    simpa only [add_assoc,he,add_zero] using h
  obtain ⟨m,j,hj⟩ := cycle_of_equal (step 0) (eqg 0)
  have orbit (k : ℕ) : v (k : ZMod (cycleLength n)) = .cycle m (j+k) := by
    induction k with
    | zero => simpa using hj
    | succ k ih =>
      have h := step (k : ZMod (cycleLength n))
      have he := eqg (k : ZMod (cycleLength n))
      rw [ih] at h he
      simpa only [Nat.cast_succ, ← add_assoc] using step_of_equal h he
  have h := orbit (cycleLength n)
  rw [ZMod.natCast_self,hj] at h
  have hd : cycleLength m ∣ cycleLength n := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    (by simpa using (cycle_inj h).symm)
  have mn : m = n := length_injective ((Nat.prime_dvd_prime_iff_eq (prime_length m) (prime_length n)).mp hd)
  subst m
  exact ⟨j,fun i => by simpa only [ZMod.natCast_zmod_val] using orbit i.val⟩

private theorem bridge_roots {X : ColoredGraph.{u}} {k} {a : ZMod (cycleLength 0)} {b : ZMod (cycleLength (k+1))}
    (h : CycleEdge X (.cycle 0 a) (.cycle (k+1) b)) : a = 0 ∧ b = 0 := by
  cases h
  exact ⟨rfl,rfl⟩

/-- A homomorphism between the graphs fixes each cycle point. The edges between the cycles fix their
zero vertices. -/
theorem fixes_cycles {X Y : ColoredGraph.{u}} (f : withCycles X ⟶ withCycles Y)
    (n : ℕ) (j : ZMod (cycleLength n)) : action f (.cycle n j) = .cycle n j := by
  choose rot hrot using maps_cycle f
  have zeros (k : ℕ) : rot 0 = 0 ∧ rot (k+1) = 0 := by
    have he := action_edge f (CycleEdge.bridge (X := X) k)
    simp only [hrot,add_zero] at he
    exact bridge_roots he
  have h : rot n = 0 := by cases n with | zero => exact (zeros 0).1 | succ k => exact (zeros k).2
  simpa only [h,zero_add] using hrot n j

end Cotorsion.ColoredGraph
