import WvpCpc.GBC.ComplexEquivalence
import WvpCpc.GBC.CoherentEndClasses
import WvpCpc.GBC.ExtensionCodes

namespace Cotorsion.GBC.InternalModule.Complex
open CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
open private Cotorsion.GBC.InternalModule.CoherentEnd.binary_class Cotorsion.GBC.InternalModule.CoherentEnd.op_range
  from WvpCpc.GBC.CoherentEndClasses

theorem operation_class {D E : M → M} {op : M → M → M} (c : ∀ p, h.ClassMap (op p))
    (d : h.ClassMap D) (e : h.ClassMap E)
    (cv : h.ClassMap (fun q => op (h.first (h.first q)) (h.opair (h.second (h.first q)) (h.second q)))) :
    h.ClassMap (fun p => operation (D p) (E p) (c p)) := by
  apply Cotorsion.GBC.InternalModule.CoherentEnd.binary_class d e cv (fun p=>Cotorsion.GBC.InternalModule.CoherentEnd.op_range (c p) _ _)
  intro p i mi j mj
  simpa only [h.first_pair,h.second_pair] using operation_value (c p) mi mj

theorem moduleCode_class {U : M → Fields M} (c : ∀ i, h.ClassMap (fun p=>U p i)) : h.ClassMap (fun p=>code h (U p)) :=
  ((c 0).pair h (c 1)).pair h ((c 2).pair h (c 3))

def codeOf (K : Complex h R) := h.tupleCode ![code h K.X₁,code h K.X₂,code h K.X₃,K.f,K.g]

namespace Pieces
variable (A : RingAxioms h R) {X : M → Fields M} (c : ∀ i, h.ClassMap (fun p=>X p i))

include c in
theorem carrier_class (i : Fin 3) : h.ClassMap (fun p=>carrier A (X p) i) := by
  let U (q : M) := h.bin (X (h.first q) 3) (idempotent A i) (h.second q)
  have u : h.ClassMap U := ((h.classMap_first.comp h (c 3)).apply h (h.classMap_const (idempotent A i))).apply h h.classMap_second
  let T := {q | U q=h.second q}
  have ct : T∈classes := u.equalizer h h.classMap_second
  have eq : (fun p=>carrier A (X p) i)=(fun p=>h.classSection ct p (X p 0)) := by
    funext p
    apply h.extensional
    intro x
    simp only [mem_carrier,h.mem_classSection,T,U,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  exact eq.symm ▸ h.classMap_classSection ct h.classMap_id (c 0)

include c in
theorem fields_class (i : Fin 3) (j : Fin 4) : h.ClassMap (fun p=>fields A (X p) i j) := by
  let cc := carrier_class A c i
  fin_cases j
  · exact cc
  · exact c 1
  · exact h.classMap_restrictBin (c 2) cc cc
  · apply operation_class (fun p => ((h.classMap_const (X p 3)).apply h (h.classMap_first.comp h (diagCode_class R))).apply h h.classMap_second) (h.classMap_const (R 0)) cc
    have cv := (((h.classMap_first.comp h h.classMap_first).comp h (c 3)).apply h ((h.classMap_first.comp h h.classMap_second).comp h (diagCode_class R))).apply h h.classMap_second
    simpa only [h.first_pair,h.second_pair,Function.comp_apply] using cv

include c in
theorem differential_class (i : Fin 3) (e : Triangular A.Elements) : h.ClassMap (fun p=>differential A (X p) i e) :=
  h.classMap_restrict ((c 3).apply h (h.classMap_const _)) (carrier_class A c i)

def codeOfModule (X : Fields M) := h.tupleCode ![code h (fields A X 0),code h (fields A X 1),code h (fields A X 2),
  differential A X 0 Triangular.e₀₁,differential A X 1 Triangular.e₁₂]

include c in
theorem code_class : h.ClassMap (fun p=>codeOfModule A (X p)) := by
  apply h.classMap_tupleCode
  intro i
  fin_cases i
  · exact moduleCode_class (fields_class A c 0)
  · exact moduleCode_class (fields_class A c 1)
  · exact moduleCode_class (fields_class A c 2)
  · exact differential_class A c 0 _
  · exact differential_class A c 1 _

theorem code_eq {Y : Fields M} (m : RightModule h (TriangularRing.fields (h:=h) R) Y) : codeOfModule A Y=codeOf (complex A m) := rfl

def classOf (C : Set M) := (fun p=>codeOfModule A (readFields h p)) ⁻¹' C

theorem classOf_mem {C : Set M} (c : C∈classes) : classOf A C∈classes := (code_class A (readFields_class h)).preimage h c
theorem mem_classOf {C : Set M} (X : Fields M) : code h X ∈ classOf A C ↔ codeOfModule A X ∈ C := by simp only [classOf,Set.mem_preimage,readFields_code]

end Pieces
end
end Cotorsion.GBC.InternalModule.Complex
