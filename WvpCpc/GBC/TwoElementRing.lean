import WvpCpc.GBC.InternalAlgebra
import WvpCpc.GBC.Homomorphisms

namespace Cotorsion.GBC.TwoElementRing
open InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

def bit : Bool → M
  | false => h.emptySet
  | true => h.successor h.emptySet

def carrier := h.upair (bit h false) (bit h true)

theorem bit_injective : Function.Injective (bit h) := by
  have e : bit h true ≠ bit h false := fun eq => h.not_mem_empty _ (eq ▸ (show r (bit h false) (bit h true) from (h.mem_successor _ _).2 (Or.inl rfl)))
  intro a b eq
  cases a <;> cases b <;> first | rfl | exact (e eq).elim | exact (e eq.symm).elim

theorem mem_carrier {z : M} : r z (carrier h) ↔ ∃ a, bit h a = z := by
  rw [carrier,h.mem_upair]
  exact ⟨fun H => H.elim (fun e => ⟨false,e.symm⟩) (fun e => ⟨true,e.symm⟩),
    fun ⟨a,e⟩ => by cases a <;> first | exact Or.inl e.symm | exact Or.inr e.symm⟩

def row (f : Bool → M) := h.upair (h.opair (bit h false) (f false)) (h.opair (bit h true) (f true))

private theorem entry_row (f : Bool → M) {i y : M} :
    GraphEntry r (row h f) i y ↔ ∃ b, i = bit h b ∧ y = f b := by
  rw [h.graphEntry_iff,row,h.mem_upair]
  constructor
  · exact fun H => H.elim (fun e => ⟨false,h.opair_inj e⟩) (fun e => ⟨true,h.opair_inj e⟩)
  · rintro ⟨b,rfl,rfl⟩
    cases b <;> simp

private theorem row_function {C : M} {f : Bool → M} (v : ∀ a, r (f a) C) : IsFunction r (carrier h) C (row h f) := by
  constructor
  · intro p hp
    obtain eq | eq := h.mem_upair.1 hp
    · exact ⟨_,_,(mem_carrier h).2 ⟨false,rfl⟩,v false,h.ordered_iff.2 eq⟩
    · exact ⟨_,_,(mem_carrier h).2 ⟨true,rfl⟩,v true,h.ordered_iff.2 eq⟩
  · rintro x hx
    obtain ⟨b,rfl⟩ := (mem_carrier h).1 hx
    refine ⟨f b,(entry_row h f).2 ⟨b,rfl,rfl⟩,?_⟩
    intro z hz
    obtain ⟨a,e,rfl⟩ := (entry_row h f).1 hz
    exact congrArg f ((bit_injective h e).symm)

private theorem row_value {C : M} {f : Bool → M} (v : ∀ a, r (f a) C) (a : Bool) :
    h.value (row h f) (bit h a) = f a :=
  h.value_eq_of_entry (row_function h v) ((mem_carrier h).2 ⟨a,rfl⟩) ((entry_row h f).2 ⟨a,rfl,rfl⟩)

def operation (f : Bool → Bool → Bool) := row h (fun a => row h (bit h ∘ f a))

private theorem rows_mem (f : Bool → Bool → Bool) (a : Bool) :
    r (row h (bit h ∘ f a)) (h.functions (carrier h) (carrier h)) :=
  h.mem_functions.2 (row_function h (fun b => (mem_carrier h).2 ⟨f a b,rfl⟩))

theorem operation_function (f : Bool → Bool → Bool) : IsFunction r (carrier h) (h.functions (carrier h) (carrier h)) (operation h f) :=
  row_function h (rows_mem h f)

theorem operation_value (f : Bool → Bool → Bool) (a b : Bool) :
    h.bin (operation h f) (bit h a) (bit h b) = bit h (f a b) := by
  rw [Model.bin,operation,row_value h (rows_mem h f)]
  exact row_value h (fun i => (mem_carrier h).2 ⟨f a i,rfl⟩) b

def fields : RingFields M := ![carrier h,bit h false,bit h true,operation h Bool.xor,operation h Bool.and]

private theorem forall_bit {P : M → Prop} (f : ∀ a, P (bit h a)) :
    ∀ x, r x (carrier h) → P x := by
  intro x hx
  obtain ⟨a,rfl⟩ := (mem_carrier h).1 hx
  exact f a

private theorem add_bit (a b : Bool) :
    h.bin ((fields h) 3) (bit h a) (bit h b) = bit h (a.xor b) :=
  operation_value h Bool.xor a b

private theorem mul_bit (a b : Bool) :
    h.bin ((fields h) 4) (bit h a) (bit h b) = bit h (a && b) :=
  operation_value h Bool.and a b

/-- The field of two elements, as a ring in the given GBC model. -/
theorem axioms : RingAxioms h (fields h) := by
  have mem (b : Bool) := (mem_carrier h).2 ⟨b,rfl⟩
  have zero_eq : (fields h) 1 = bit h false := rfl
  have one_eq : (fields h) 2 = bit h true := rfl
  refine ⟨⟨mem false,operation_function h _,?_,?_,?_,?_⟩,mem true,operation_function h _,?_,?_,?_,?_,?_⟩
  · exact forall_bit h fun a => forall_bit h fun b => forall_bit h fun c => by
      simp only [add_bit]
      cases a <;> cases b <;> cases c <;> rfl
  · exact forall_bit h fun a => by rw [zero_eq,add_bit]; cases a <;> rfl
  · exact forall_bit h fun a => ⟨bit h a,mem a,by rw [zero_eq,add_bit]; cases a <;> rfl⟩
  · exact forall_bit h fun a => forall_bit h fun b => by
      simp only [add_bit]
      cases a <;> cases b <;> rfl
  · exact forall_bit h fun a => forall_bit h fun b => forall_bit h fun c => by
      simp only [mul_bit]
      cases a <;> cases b <;> cases c <;> rfl
  · exact forall_bit h fun a => by rw [one_eq,mul_bit]; cases a <;> rfl
  · exact forall_bit h fun a => by rw [one_eq,mul_bit]; cases a <;> rfl
  · exact forall_bit h fun a => forall_bit h fun b => forall_bit h fun c => by
      simp only [add_bit,mul_bit]
      cases a <;> cases b <;> cases c <;> rfl
  · exact forall_bit h fun a => forall_bit h fun b => forall_bit h fun c => by
      simp only [add_bit,mul_bit]
      cases a <;> cases b <;> cases c <;> rfl

theorem mul_comm {x y : M} (hx : r x ((fields h) 0)) (hy : r y ((fields h) 0)) :
    h.bin ((fields h) 4) x y = h.bin ((fields h) 4) y x := by
  obtain ⟨a,rfl⟩ := (mem_carrier h).1 hx
  obtain ⟨b,rfl⟩ := (mem_carrier h).1 hy
  rw [mul_bit,mul_bit]
  cases a <;> cases b <;> rfl

theorem zero_ne_one : (fields h) 1 ≠ (fields h) 2 :=
  fun e => Bool.noConfusion (bit_injective h (show bit h false = bit h true from e))

end
end Cotorsion.GBC.TwoElementRing
