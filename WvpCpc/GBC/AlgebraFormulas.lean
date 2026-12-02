import WvpCpc.GBC.SetFormula
import WvpCpc.GBC.CPC

namespace Cotorsion.GBC.AlgebraFormula
open InverseSystem.Material SetFormula
universe u
variable {k : ℕ}

abbrev var := Expr.var (A := ℕ)
def bin (o a b : Expr ℕ) := Expr.app (.app o a) b

def functionTo (a f : ℕ) (codomain : SetFormula k) : SetFormula k :=
  (allIn 20 (var f) (.exIn 21 (var a) (.ex 22 (codomain.conj (.eq (var 20) (.pair (var 21) (var 22))))))).conj
    (allIn 20 (var a) (.ex 21 ((.mem (.pair (var 20) (var 21)) (var f) : SetFormula k).conj
      (.all 22 ((.mem (.pair (var 20) (var 22)) (var f) : SetFormula k).imp (.eq (var 22) (var 21)))))))

/-- The graph in the third variable is a function from the first set to the second. -/
def function : SetFormula k := functionTo 0 2 (.mem (var 22) (var 1))

/-- A curried operation on the first two sets with values in the third set. -/
def binaryFunction : SetFormula k := functionTo 0 3 (function.call [var 1,var 2,var 22])


variable (K : Fin k → Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u})

@[simp] theorem holds_function : holds K function ρ ↔ ZFSet.IsFunc (ρ 0) (ρ 1) (ρ 2) := by
  simp [function,functionTo,SetFormula.allIn,SetFormula.exIn,holds,var,Expr.eval,Function.update,ZFSet.IsFunc,ZFSet.subset_def,ExistsUnique,ZFSet.mem_prod]

@[simp] theorem holds_binaryFunction : holds K binaryFunction ρ ↔ ZFSet.IsFunc (ρ 0) (ZFSet.funs (ρ 1) (ρ 2)) (ρ 3) := by
  simp [binaryFunction,functionTo,SetFormula.allIn,SetFormula.exIn,holds,SetFormula.call,holds_function,var,Expr.eval,Function.update,ZFSet.IsFunc,ZFSet.subset_def,ExistsUnique,ZFSet.mem_prod,ZFSet.mem_funs]

def conjunction : List (SetFormula k) → SetFormula k
  | [] => SetFormula.imp .falsum .falsum
  | p :: ps => p.conj (conjunction ps)

def forallIn (vars : List (ℕ × Expr ℕ)) (p : SetFormula k) :=
  vars.foldr (fun (i,a) q => SetFormula.allIn i a q) p

/-- The carrier, zero and addition of an abelian group. -/
def additive : SetFormula k :=
  let A := var 0
  let zero := var 1
  let add := bin (var 2)
  let x := var 20
  let y := var 21
  let z := var 22
  conjunction [
    .mem zero A,
    binaryFunction.call [A,A,A,var 2],
    forallIn [(20,A),(21,A),(22,A)] (.eq (add (add x y) z) (add x (add y z))),
    forallIn [(20,A)] (.eq (add zero x) x),
    forallIn [(20,A)] (SetFormula.exIn 21 A (.eq (add y x) zero)),
    forallIn [(20,A),(21,A)] (.eq (add x y) (add y x))]

@[simp] theorem holds_additive : holds K additive ρ ↔ AdditiveAxioms (ρ 0) (ρ 1) (ρ 2) := by
  simp [additive, conjunction, forallIn, SetFormula.allIn, SetFormula.exIn, holds, SetFormula.call, bin, ModuleCode.bin, var, Expr.eval, Function.update]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun h => ⟨h.zero_mem,h.add_func,h.assoc,h.zero_add,h.inverse,h.comm⟩⟩

/-- The right module equations over a ring with its usual multiplication. -/
def rightModule : SetFormula k :=
  let R := var 0
  let A := var 5
  let zero := var 6
  let add := bin (var 7)
  let smul := bin (var 8)
  let x := var 20
  let y := var 21
  let z := var 22
  conjunction [
    additive.call [A,zero,var 7],
    binaryFunction.call [R,A,A,var 8],
    forallIn [(20,A)] (.eq (smul (var 2) x) x),
    forallIn [(20,R),(21,R),(22,A)] (.eq (smul (bin (var 4) y x) z) (smul x (smul y z))),
    forallIn [(20,R),(21,A),(22,A)] (.eq (smul x (add y z)) (add (smul x y) (smul x z))),
    forallIn [(20,R)] (.eq (smul x zero) zero),
    forallIn [(20,R),(21,R),(22,A)] (.eq (smul (bin (var 3) x y) z) (add (smul x z) (smul y z))),
    forallIn [(20,A)] (.eq (smul (var 1) x) zero)]

@[simp] theorem holds_rightModule : holds K rightModule ρ ↔ ModuleCode.RightAxioms
    ⟨ρ 0,ρ 1,ρ 2,ρ 3,ρ 4⟩ ⟨ρ 5,ρ 6,ρ 7,ρ 8⟩ := by
  simp [rightModule, conjunction, forallIn, SetFormula.allIn, SetFormula.exIn, holds, SetFormula.call, bin, ModuleCode.bin, var, Expr.eval, Function.update]
  exact ⟨fun ⟨a,b,c,d,e,f,g,i⟩ => ⟨a,b,c,d,e,f,g,i⟩,fun h =>
    ⟨h.toAdditiveAxioms,h.smul_func,h.one_smul,h.mul_smul,h.smul_add,h.smul_zero,h.add_smul,h.zero_smul⟩⟩

/-- The set graph of a linear map. -/
def linear : SetFormula k :=
  let R := var 0
  let A := var 1
  let f := Expr.app (var 9)
  let x := var 20
  let y := var 21
  conjunction [
    function.call [A,var 5,var 9],
    forallIn [(20,A),(21,A)] (.eq (f (bin (var 3) x y)) (bin (var 7) (f x) (f y))),
    forallIn [(20,R),(21,A)] (.eq (f (bin (var 4) x y)) (bin (var 8) x (f y)))]

@[simp] theorem holds_linear : holds K linear ρ ↔ ModuleCode.IsLinear (ρ 0)
    ⟨ρ 1,ρ 2,ρ 3,ρ 4⟩ ⟨ρ 5,ρ 6,ρ 7,ρ 8⟩ (ρ 9) := by
  simp [linear, conjunction, forallIn, ModuleCode.IsLinear, SetFormula.allIn, SetFormula.exIn, holds, SetFormula.call, bin, ModuleCode.bin, var, Expr.eval, Function.update]

/-- A short exact sequence of right modules, with all quantifiers over material sets. -/
def shortExact : SetFormula k :=
  let X := var 1
  let Y := var 5
  let Z := var 9
  let j := Expr.app (var 13)
  let p := Expr.app (var 14)
  let x := var 20
  let y := var 21
  conjunction [
    linear.call [var 0,X,var 2,var 3,var 4,Y,var 6,var 7,var 8,var 13],
    linear.call [var 0,Y,var 6,var 7,var 8,Z,var 10,var 11,var 12,var 14],
    forallIn [(20,X),(21,X)] (.imp (.eq (j x) (j y)) (.eq x y)),
    forallIn [(20,Z)] (SetFormula.exIn 21 Y (.eq (p y) x)),
    forallIn [(20,Y)] (.iff (.eq (p x) (var 10)) (SetFormula.exIn 21 X (.eq (j y) x)))]

@[simp] theorem holds_shortExact : holds K shortExact ρ ↔ ModuleCode.ShortExact (ρ 0)
    ⟨ρ 1,ρ 2,ρ 3,ρ 4⟩ ⟨ρ 5,ρ 6,ρ 7,ρ 8⟩ ⟨ρ 9,ρ 10,ρ 11,ρ 12⟩ (ρ 13) (ρ 14) := by
  simp [shortExact,conjunction,forallIn,ModuleCode.ShortExact, SetFormula.allIn, SetFormula.exIn, holds, SetFormula.call, bin, ModuleCode.bin, var, Expr.eval, Function.update]

/-- Existence of a section of the coded homomorphism. -/
def hasSection : SetFormula k := .ex 10 ((linear.call [var 0,var 5,var 6,var 7,var 8,var 1,var 2,var 3,var 4,var 10]).conj
  (SetFormula.allIn 20 (var 5) (.eq (Expr.app (var 9) (Expr.app (var 10) (var 20))) (var 20))))

@[simp] theorem holds_hasSection : holds K hasSection ρ ↔ ModuleCode.HasSection (ρ 0)
    ⟨ρ 1,ρ 2,ρ 3,ρ 4⟩ ⟨ρ 5,ρ 6,ρ 7,ρ 8⟩ (ρ 9) := by
  simp [hasSection,ModuleCode.HasSection, SetFormula.allIn, SetFormula.exIn, holds, SetFormula.call, bin, ModuleCode.bin, var, Expr.eval, Function.update]

def fields (i : ℕ) := [var i,var (i+1),var (i+2),var (i+3)]
def moduleCode (i : ℕ) : Expr ℕ := .pair (.pair (var i) (var (i+1))) (.pair (var (i+2)) (var (i+3)))
def ex4 (i : ℕ) (p : SetFormula k) := SetFormula.ex i (.ex (i+1) (.ex (i+2) (.ex (i+3) p)))
def all4 (i : ℕ) (p : SetFormula k) := SetFormula.all i (.all (i+1) (.all (i+2) (.all (i+3) p)))
def ringFields := [var 0,var 1,var 2,var 3,var 4]
def moduleAt (i : ℕ) : SetFormula k := rightModule.call (ringFields ++ fields i)

end Cotorsion.GBC.AlgebraFormula
