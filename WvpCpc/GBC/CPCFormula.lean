import WvpCpc.GBC.Successor

namespace Cotorsion.GBC.AlgebraFormula
open InverseSystem.Material SetFormula
universe u
variable {k : ℕ}

def ring : SetFormula k :=
  let R := var 0
  let one := var 2
  let add := bin (var 3)
  let mul := bin (var 4)
  let x := var 20
  let y := var 21
  let z := var 22
  let law (p : SetFormula k) := SetFormula.allIn 20 R (SetFormula.allIn 21 R (SetFormula.allIn 22 R p))
  conjunction [
    additive.call [R,var 1,var 3], .mem one R, binaryFunction.call [R,R,R,var 4],
    law (.eq (mul (mul x y) z) (mul x (mul y z))),
    SetFormula.allIn 20 R (.eq (mul one x) x), SetFormula.allIn 20 R (.eq (mul x one) x),
    law (.eq (mul x (add y z)) (add (mul x y) (mul x z))),
    law (.eq (mul (add x y) z) (add (mul x z) (mul y z)))]

/-- Ext¹(X,Y) = 0. Variables 0–4 give the ring, 5–8 give X, and 9–12 give Y. -/
def orthogonal : SetFormula k :=
  let X := fields 5
  let Y := fields 9
  let E := fields 13
  all4 13 (.imp (moduleAt 13) (.all 17 (.all 18 (.imp
    (shortExact.call ([var 0] ++ Y ++ E ++ X ++ [var 17,var 18]))
    (hasSection.call ([var 0] ++ E ++ X ++ [var 18]))))))

/-- The two equalities defining a cotorsion pair with class parameters A and B. -/
def pair : SetFormula 2 :=
  let X := fields 5
  let Y := fields 9
  let A : SetFormula 2 := .pred 0 (moduleCode 5)
  let B : SetFormula 2 := .pred 1 (moduleCode 9)
  let O : SetFormula 2 := orthogonal.call (ringFields ++ X ++ Y)
  .conj (all4 5 (.imp (moduleAt 5) (.iff A (all4 9 (.imp (moduleAt 9) (.imp B O))))))
    (all4 9 (.imp (moduleAt 9) (.iff B (all4 5 (.imp (moduleAt 5) (.imp A O))))))

/-- The two short exact sequences defining completeness. -/
def complete : SetFormula 2 :=
  let X := fields 5
  let K := fields 9
  let E := fields 13
  let seq (Z : List (Expr ℕ)) := ex4 9 (ex4 13 (conjunction [moduleAt 9,moduleAt 13,
    .pred 1 (moduleCode 9), .pred 0 (moduleCode 13),
    .ex 17 (.ex 18 (shortExact.call ([var 0] ++ Z ++ [var 17,var 18])))]))
  all4 5 (.imp (moduleAt 5) (.conj (seq (K ++ E ++ X)) (seq (X ++ K ++ E))))

/-- The elementary matrix of CPC after its two class quantifiers. -/
def cpc : SetFormula 2 := .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp ring (.imp pair complete))))))

variable (K : Fin k → Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u})
@[simp] theorem holds_ring : holds K ring ρ ↔ RingCode.Axioms ⟨ρ 0,ρ 1,ρ 2,ρ 3,ρ 4⟩ := by
  simp [ring,conjunction,SetFormula.allIn,SetFormula.holds,SetFormula.call,bin,ModuleCode.bin,var,Expr.eval,Function.update]
  exact ⟨fun ⟨a,b,c,d,e,f,g,i⟩ => ⟨a,b,c,d,e,f,g,i⟩,fun h =>
    ⟨h.toAdditiveAxioms,h.one_mem,h.mul_func,h.mul_assoc,h.one_mul,h.mul_one,h.left_distrib,h.right_distrib⟩⟩

@[simp] theorem holds_orthogonal : holds K orthogonal ρ ↔ RingCode.Orthogonal ⟨ρ 0,ρ 1,ρ 2,ρ 3,ρ 4⟩
    ⟨ρ 5,ρ 6,ρ 7,ρ 8⟩ ⟨ρ 9,ρ 10,ρ 11,ρ 12⟩ := by
  simp [orthogonal,all4,moduleAt,fields,ringFields,holds,SetFormula.call,var,Expr.eval,Function.update]
  exact ⟨fun h ⟨x,z,a,s⟩ => h x z a s,fun h x z a s => h ⟨x,z,a,s⟩⟩

variable (C : Fin 2 → Set ZFSet.{u})
@[simp] theorem holds_pair : holds C pair ρ ↔ RingCode.IsPair ⟨ρ 0,ρ 1,ρ 2,ρ 3,ρ 4⟩ (C 0) (C 1) := by
  simp [pair,all4,moduleAt,fields,ringFields,holds,SetFormula.call,moduleCode,var,Expr.eval,Function.update]
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · rintro ⟨x,z,a,s⟩ hx
      exact (hl x z a s hx).trans ⟨fun h ⟨y,u,b,t⟩ => h y u b t,fun h y u b t => h ⟨y,u,b,t⟩⟩
    · rintro ⟨y,u,b,t⟩ hy
      exact (hr y u b t hy).trans ⟨fun h ⟨x,z,a,s⟩ => h x z a s,fun h x z a s => h ⟨x,z,a,s⟩⟩
  · intro h
    exact ⟨fun x z a s hx => (h.left_iff ⟨x,z,a,s⟩ hx).trans ⟨fun hh y u b t => hh ⟨y,u,b,t⟩,fun hh ⟨y,u,b,t⟩ => hh y u b t⟩,
      fun y u b t hy => (h.right_iff ⟨y,u,b,t⟩ hy).trans ⟨fun hh x z a s => hh ⟨x,z,a,s⟩,fun hh ⟨x,z,a,s⟩ => hh x z a s⟩⟩

@[simp] theorem holds_complete : holds C complete ρ ↔ RingCode.Complete ⟨ρ 0,ρ 1,ρ 2,ρ 3,ρ 4⟩ (C 0) (C 1) := by
  simp [complete,all4,ex4,moduleAt,fields,ringFields,conjunction,holds,SetFormula.call,moduleCode,var,Expr.eval,Function.update,-exists_and_left,-exists_and_right]
  constructor
  · rintro h ⟨x,z,a,s⟩ hx
    obtain ⟨⟨c,d,e,f,g,i,j,k,hl⟩,⟨c',d',e',f',g',i',j',k',hr⟩⟩ := h x z a s hx
    exact ⟨⟨⟨c,d,e,f⟩,⟨g,i,j,k⟩,hl⟩,⟨⟨c',d',e',f'⟩,⟨g',i',j',k'⟩,hr⟩⟩
  · intro h x z a s hx
    obtain ⟨⟨⟨c,d,e,f⟩,⟨g,i,j,k⟩,hl⟩,⟨⟨c',d',e',f'⟩,⟨g',i',j',k'⟩,hr⟩⟩ := h ⟨x,z,a,s⟩ hx
    exact ⟨⟨c,d,e,f,g,i,j,k,hl⟩,⟨c',d',e',f',g',i',j',k',hr⟩⟩

@[simp] theorem holds_cpc : holds C cpc ρ ↔
    ∀ R : RingCode.{u}, R.Axioms → R.IsPair (C 0) (C 1) → R.Complete (C 0) (C 1) := by
  simp [cpc,holds,Function.update]
  exact ⟨fun h ⟨v,z,o,a,m⟩ => h v z o a m,fun h v z o a m => h ⟨v,z,o,a,m⟩⟩

end Cotorsion.GBC.AlgebraFormula

namespace Cotorsion.GBC
open InverseSystem.Material
universe u

/-- The elementary set formula after the two universal class quantifiers in CPC. -/
def cpcSentence : Elementary 2 0 := .all (AlgebraFormula.cpc.compile (fun _ => .var 0))

/-- Satisfaction of CPC in an arbitrary two-sorted class structure. -/
def SatisfiesCPC {M : Type u} (r : M → M → Prop) (classes : Set (Set M)) : Prop :=
  ∀ A ∈ classes, ∀ B ∈ classes, cpcSentence.realize r ![A,B] Fin.elim0

/-- Satisfaction of the class-theoretic sentence in the material universe. -/
theorem satisfiesCPC_iff {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes) :
    SatisfiesCPC MaterialMem classes ↔ ModelCPC classes := by
  have hc (A B : Set ZFSet.{u}) : cpcSentence.realize MaterialMem ![A,B] Fin.elim0 ↔
      ∀ R : RingCode.{u}, R.Axioms → R.IsPair A B → R.Complete A B := by
    change (∀ x : ZFSet.{u}, (AlgebraFormula.cpc.compile _).realize _ _ (Fin.cons x Fin.elim0)) ↔ _
    simp only [SetFormula.realize_compile h,SetFormula.interpret_material_iff,AlgebraFormula.holds_cpc,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact ⟨fun H => H ∅,fun H _ => H⟩
  exact ⟨fun H R hr A hA B hB => (hc A B).1 (H A hA B hB) R hr,
    fun H A hA B hB => (hc A B).2 (fun R hr => H R hr A hA B hB)⟩

end Cotorsion.GBC
