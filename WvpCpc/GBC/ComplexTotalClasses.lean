import WvpCpc.GBC.ComplexClassCodes
import WvpCpc.GBC.ComplexPieceMaps

namespace Cotorsion.GBC.InternalModule.Complex
open CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable {K L : M → Complex h R}

theorem object_code_class (ct : ∀ i j, h.ClassMap (fun p=>(K p).term i j)) (cf : h.ClassMap (fun p=>(K p).f)) (cg : h.ClassMap (fun p=>(K p).g)) :
    h.ClassMap (fun p=>codeOf (K p)) := by
  apply h.classMap_tupleCode
  intro i
  fin_cases i
  · exact moduleCode_class (ct 0)
  · exact moduleCode_class (ct 1)
  · exact moduleCode_class (ct 2)
  · exact cf
  · exact cg

theorem object_data_class (ck : h.ClassMap (fun p=>codeOf (K p))) :
    (∀ i j, h.ClassMap (fun p=>(K p).term i j)) ∧ h.ClassMap (fun p=>(K p).f) ∧ h.ClassMap (fun p=>(K p).g) := by
  have c (i : Fin 5) := ck.comp h (h.classMap_tupleEntry i)
  have cut (i : Fin 3) : h.ClassMap (fun p=>code h ((K p).term i)) := by
    fin_cases i <;> first | simpa only [codeOf,Function.comp_def,h.tupleEntry_code] using c 0 | simpa only [codeOf,Function.comp_def,h.tupleEntry_code] using c 1 | simpa only [codeOf,Function.comp_def,h.tupleEntry_code] using c 2
  refine ⟨fun i j => ?_,?_,?_⟩
  · simpa only [Function.comp_def,readFields_code] using (cut i).comp h (readFields_class h j)
  · simpa only [codeOf,Function.comp_def,h.tupleEntry_code] using c 3
  · simpa only [codeOf,Function.comp_def,h.tupleEntry_code] using c 4

open private Cotorsion.GBC.InternalModule.Complex.matCoord Cotorsion.GBC.InternalModule.Complex.vecCoord from WvpCpc.GBC.ComplexTotal

theorem total_class (ck : h.ClassMap (fun p=>codeOf (K p))) : h.ClassMap (fun p=>code h (K p).total) := by
  obtain ⟨ct,cf,cg⟩ := object_data_class ck
  let cV := h.classMap_tupleSet (fun i=>ct i 0)
  let P := h.classMap_first.comp h h.classMap_first
  let q := h.classMap_first.comp h h.classMap_second
  have u (i : Fin 3) := q.comp h (h.classMap_tupleEntry i)
  have v (i : Fin 3) := h.classMap_second.comp h (h.classMap_tupleEntry i)
  have a (i : Fin 5) := q.comp h (h.classMap_tupleEntry i)
  apply moduleCode_class
  intro j
  fin_cases j
  · exact cV
  · exact h.classMap_tupleCode (fun i=>ct i 1)
  · apply operation_class (fun p=>(K p).addTuple_class) cV cV
    have add := h.classMap_tupleCode (fun i=> ((P.comp h (ct i 2)).apply h (u i)).apply h (v i))
    simpa only [addTuple,Function.comp_def,h.first_pair,h.second_pair] using add
  · apply operation_class (fun p=>(K p).scaleTuple_class) (h.classMap_const _) cV
    have s (i : Fin 3) (l : Fin 5) {w : M → M} (cw : h.ClassMap w) := ((P.comp h (ct i 3)).apply h (a l)).apply h cw
    have b (i : Fin 3) {w z : M → M} (cw : h.ClassMap w) (cz : h.ClassMap z) := ((P.comp h (ct i 2)).apply h cw).apply h cz
    apply h.classMap_tupleCode
    intro n
    fin_cases n
    · simpa only [Cotorsion.GBC.InternalModule.Complex.matCoord,Cotorsion.GBC.InternalModule.Complex.vecCoord,Function.comp_def,h.first_pair,h.second_pair] using s 0 0 (v 0)
    · simpa only [Cotorsion.GBC.InternalModule.Complex.matCoord,Cotorsion.GBC.InternalModule.Complex.vecCoord,Function.comp_def,h.first_pair,h.second_pair] using b 1 (s 1 3 ((P.comp h cf).apply h (v 0))) (s 1 1 (v 1))
    · simpa only [Cotorsion.GBC.InternalModule.Complex.matCoord,Cotorsion.GBC.InternalModule.Complex.vecCoord,Function.comp_def,h.first_pair,h.second_pair] using b 2 (s 2 4 ((P.comp h cg).apply h (v 1))) (s 2 2 (v 2))

open private Cotorsion.GBC.InternalModule.CoherentEnd.function_class from WvpCpc.GBC.CoherentEndClasses

theorem totalMap_class {F : ∀ p, Hom (K p) (L p)} (ck : h.ClassMap (fun p=>codeOf (K p))) (cf : ∀ i, h.ClassMap (fun p=>(F p).map i)) :
    h.ClassMap (fun p=>(F p).totalMap) := by
  have v := h.classMap_tupleCode (fun i:Fin 3 => (h.classMap_first.comp h (cf i)).apply h (h.classMap_second.comp h (h.classMap_tupleEntry i)))
  apply Cotorsion.GBC.InternalModule.CoherentEnd.function_class (h.classMap_tupleSet (fun i=>(object_data_class ck).1 i 0)) v
  · intro p
    obtain ⟨U,fn,_⟩ := h.table_function (h.classMap_second.comp h (F p).mapTuple_class) h.emptySet (K p).carrier
    exact ⟨U,fn⟩
  · intro p x mx
    change h.value (F p).totalMap x=h.tupleCode (fun i => h.value ((F (h.first (h.opair p x))).map i) (h.tupleEntry i (h.second (h.opair p x))))
    rw [h.first_pair,h.second_pair]
    exact (F p).totalMap_value mx

end
end Cotorsion.GBC.InternalModule.Complex
