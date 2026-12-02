import WvpCpc.GBC.BoundedExtensions
import WvpCpc.GBC.DefinableClasses

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Model
include h in
theorem and_class {P Q : M → Prop} (p : {x | P x} ∈ classes) (q : {x | Q x} ∈ classes) :
    {x | P x ∧ Q x} ∈ classes := by
  have H := h.comprehension ((Elementary.pred 0 0).conj (.pred 1 0) : Elementary 2 1) ![{x | P x},{x | Q x}]
    (fun i => by fin_cases i <;> first | exact p | exact q) Fin.elim0
  simpa [Elementary.classOf] using H

theorem subset_class {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) : {x | SubsetOf r (f x) (g x)} ∈ classes := by
  have H := h.elementary_class (Elementary.subsetOf (k := 0) (n := 2) 0 1) (K := Fin.elim0)
    (fun i => Fin.elim0 i) ![f,g] (fun i => by fin_cases i <;> assumption)
  simpa using H
end Model

namespace InternalModule
variable {R : RingFields M}

theorem readFields_class (h : Model r classes) (k : Fin 4) : h.ClassMap (fun z => readFields h z k) := by
  fin_cases k
  · exact h.classMap_first.comp h h.classMap_first
  · exact h.classMap_first.comp h h.classMap_second
  · exact h.classMap_second.comp h h.classMap_first
  · exact h.classMap_second.comp h h.classMap_second

private theorem module_class (R : RingFields M) {Y : M → Fields M} (ys : ∀ i, h.ClassMap (fun z => Y z i)) :
    {z | RightModule h R (Y z)} ∈ classes := by
  let v : Fin 9 → M → M := ![fun _ => R 0,fun _ => R 1,fun _ => R 2,fun _ => R 3,fun _ => R 4,
    fun z => Y z 0,fun z => Y z 1,fun z => Y z 2,fun z => Y z 3]
  have cls := h.formula_class AlgebraFormula.rightModule (K := fun i : Fin 0 => i.elim0) (fun i => i.elim0) v
    (fun i => by fin_cases i <;> first | exact h.classMap_const _ | exact ys _)
  convert cls using 1
  ext z
  rw [Set.mem_setOf_eq,Set.mem_setOf_eq,interpret_rightModule]
  change RightModule h R (Y z) ↔ RightModule h ![R 0,R 1,R 2,R 3,R 4] ![Y z 0,Y z 1,Y z 2,Y z 3]
  have er : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl
  have ey : ![Y z 0,Y z 1,Y z 2,Y z 3] = Y z := by funext i; fin_cases i <;> rfl
  rw [er,ey]

set_option maxHeartbeats 3000000 in
theorem submodule_class (R : RingFields M) {X Y : M → Fields M} (xs : ∀ i, h.ClassMap (fun z => X z i))
    (ys : ∀ i, h.ClassMap (fun z => Y z i)) : {z | IsSubmodule h R (X z) (Y z)} ∈ classes := by
  open AlgebraFormula in
  let φ : SetFormula 0 := conjunction [
    SetFormula.allIn 20 (var 0) (.mem (var 20) (var 4)), .eq (var 1) (var 5),
    forallIn [(20,var 0),(21,var 0)] (.eq (bin (var 2) (var 20) (var 21)) (bin (var 6) (var 20) (var 21))),
    forallIn [(20,var 8),(21,var 0)] (.eq (bin (var 3) (var 20) (var 21)) (bin (var 7) (var 20) (var 21)))]
  let v : Fin 9 → M → M := ![fun z => X z 0,fun z => X z 1,fun z => X z 2,fun z => X z 3,
    fun z => Y z 0,fun z => Y z 1,fun z => Y z 2,fun z => Y z 3,fun _ => R 0]
  have cls := h.formula_class φ (K := Fin.elim0) (fun i => i.elim0) v
    (fun i => by fin_cases i <;> first | exact xs _ | exact ys _ | exact h.classMap_const _)
  convert cls using 1
  ext z
  simp only [Set.mem_setOf_eq,φ,AlgebraFormula.conjunction,AlgebraFormula.forallIn,SetFormula.allIn,SetFormula.interpret,
    SetTerm.interpret,Function.update,AlgebraFormula.var,AlgebraFormula.bin]
  exact ⟨fun p => ⟨p.subset,p.zero,p.add,p.smul,id⟩,fun ⟨a,b,c,d,_⟩ => ⟨a,b,c,d⟩⟩

private theorem essential_class (R : RingFields M) (X : Fields M) {Y : M → Fields M} (ys : ∀ i, h.ClassMap (fun z => Y z i)) :
    {z | Essential h R X (Y z) (h.identity (X 0))} ∈ classes := by
  open AlgebraFormula in
  let φ : SetFormula 0 := SetFormula.allIn 20 (var 0) (((.eq (var 20) (var 1) : SetFormula 0).imp .falsum).imp
    (.exIn 21 (var 3) (.exIn 22 (var 4) ((.eq (bin (var 2) (var 21) (var 20)) (.app (var 5) (var 22)) : SetFormula 0).conj
      ((.eq (.app (var 5) (var 22)) (var 1) : SetFormula 0).imp .falsum)))))
  let v : Fin 6 → M → M := ![fun z => Y z 0,fun z => Y z 1,fun z => Y z 3,fun _ => R 0,fun _ => X 0,fun _ => h.identity (X 0)]
  have cls := h.formula_class φ (K := Fin.elim0) (fun i => i.elim0) v (fun i => by fin_cases i <;> first | exact ys _ | exact h.classMap_const _)
  exact cls

private theorem extension_class (R : RingFields M) (X : Fields M) (U : M) :
    {z | z = code h (readFields h z) ∧ BoundedExtension h R X U (readFields h z)} ∈ classes := by
  let Y := readFields h
  have cs := readFields_class h
  have canonical := h.classMap_id.equalizer h (((cs 0).pair h (cs 1)).pair h ((cs 2).pair h (cs 3)))
  have valid := h.and_class (module_class R cs) (h.and_class (h.subset_class (cs 0) (h.classMap_const U))
    (h.and_class (submodule_class R (X := fun _ => X) (fun _ => h.classMap_const _) cs) (essential_class R X cs)))
  have all := h.and_class canonical valid
  convert all using 1
  ext z
  change (_ ∧ BoundedExtension h R X U (Y z)) ↔ _ ∧ RightModule h R (Y z) ∧ _ ∧ _ ∧ _
  exact and_congr_right fun _ => ⟨fun e => ⟨e.module,e.bounded,e.inclusion,e.essential⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

private theorem function_bound {A B U V f : M} (func : IsFunction r A B f) (subA : SubsetOf r A U) (subB : SubsetOf r B V) :
    r f (h.powerSet (h.product U V)) :=
  (h.mem_powerSet _ _).2 fun p hp => by
    obtain ⟨x,y,hx,hy,e⟩ := func.1 p hp
    exact h.mem_product.2 ⟨x,subA _ hx,y,subB _ hy,h.ordered_iff.1 e⟩

/-- All essential extensions with carrier in U form a set of module codes. -/
theorem extension_set (h : Model r classes) (R : RingFields M) (X : Fields M) (U : M) :
    ∃ P, ∀ z, r z P ↔ ∃ E : Fields M, z = code h E ∧ BoundedExtension h R X U E := by
  let A := h.powerSet (h.product U U)
  let B := h.product (h.product (h.powerSet U) U) (h.product (h.powerSet (h.product U A)) (h.powerSet (h.product (R 0) A)))
  obtain ⟨P,mem⟩ := h.separation _ (extension_class R X U) B
  refine ⟨P,fun z => (mem z).trans ?_⟩
  constructor
  · rintro ⟨_,eqn,c⟩
    exact ⟨_,eqn,c⟩
  · rintro ⟨E,rfl,c⟩
    have sub : SubsetOf r (h.functions (E 0) (E 0)) A := fun f hf => function_bound (h.mem_functions.1 hf) c.bounded c.bounded
    refine ⟨h.pair_mem_product.2 ⟨h.pair_mem_product.2 ⟨(h.mem_powerSet _ _).2 c.bounded,c.bounded _ c.module.zero_mem⟩,
      h.pair_mem_product.2 ⟨function_bound c.module.add_func c.bounded sub,function_bound c.module.smul_func (fun _ e => e) sub⟩⟩,?_⟩
    simp only [Set.mem_setOf_eq,readFields_code,true_and,c]

end InternalModule
end Cotorsion.GBC
