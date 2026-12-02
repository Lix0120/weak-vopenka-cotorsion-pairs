import WvpCpc.GBC.ComplexTotal
import WvpCpc.GBC.ComplexEncodedMaps

namespace Cotorsion.GBC.InternalModule.Complex.Hom
open CategoryTheory
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable {K L N : Complex h R} (F : Hom K L)

def mapTuple (x : M) := h.tupleCode (fun i : Fin 3 => h.value (F.map i) (h.tupleEntry i x))
theorem mapTuple_class : h.ClassMap F.mapTuple := h.classMap_tupleCode (fun i => (h.classMap_const (F.map i)).apply h (h.classMap_tupleEntry i))
def totalMap := h.table _ (h.classMap_second.comp h F.mapTuple_class) h.emptySet K.carrier
theorem totalMap_value {x : M} (mx : r x K.carrier) : h.value F.totalMap x=F.mapTuple x := by
  simp only [totalMap,h.table_val _ _ _ _ mx,Function.comp_apply,h.second_pair]

theorem entry {x : M} (mx : r x K.carrier) (i : Fin 3) : h.tupleEntry i (h.value F.totalMap x)=h.value (F.map i) (h.tupleEntry i x) := by rw [F.totalMap_value mx,mapTuple,h.tupleEntry_code]

variable (A : RingAxioms h R)
def pointsTotal := ((Triangular.complexToModule A.Elements).map (pointsMap A F)).hom
theorem totalMap_encode (v : Triangular.Total (K.points A)) : h.value F.totalMap (K.encodeTuple A v)=L.encodeTuple A (F.pointsTotal A v) := by
  rw [F.totalMap_value ((K.mem_total A _).2 ⟨v,rfl⟩)]
  apply congrArg h.tupleCode
  funext i
  simp only [encodeTuple,h.tupleEntry_code]
  fin_cases i <;> rfl

include A
theorem totalMap_linear : Linear h (TriangularRing.fields (h:=h) R 0) K.total L.total F.totalMap := by
  obtain ⟨_,fn,_⟩ := h.table_function (h.classMap_second.comp h F.mapTuple_class) h.emptySet K.carrier
  exact (K.presentation A).material_linear (L.presentation A) (F.pointsTotal A) fn (F.totalMap_encode A)

theorem totalMap_id : (identity K).totalMap=h.identity K.carrier := by
  apply h.function_ext ((identity K).totalMap_linear A).func (h.identity_function _)
  intro x mx
  obtain ⟨v,rfl⟩ := (K.mem_total A _).1 mx
  apply ((identity K).totalMap_encode A v).trans
  apply Eq.trans _ (h.identity_value mx).symm
  apply congrArg (K.encodeTuple A)
  exact Prod.ext (Subtype.ext (h.identity_value v.1.2)) (Prod.ext (Subtype.ext (h.identity_value v.2.1.2)) (Subtype.ext (h.identity_value v.2.2.2)))

theorem totalMap_comp (E : Hom L N) : (F.comp E).totalMap=h.compose F.totalMap E.totalMap := by
  apply h.function_ext ((F.comp E).totalMap_linear A).func (h.compose_function (F.totalMap_linear A).func (E.totalMap_linear A).func)
  intro x mx
  obtain ⟨v,rfl⟩ := (K.mem_total A _).1 mx
  rw [h.compose_value (F.totalMap_linear A).func mx,F.totalMap_encode A v,E.totalMap_encode A (F.pointsTotal A v),(F.comp E).totalMap_encode A v]
  apply congrArg (N.encodeTuple A)
  exact Prod.ext (Subtype.ext (h.compose_value (F.linear 0).func v.1.2)) (Prod.ext (Subtype.ext (h.compose_value (F.linear 1).func v.2.1.2)) (Subtype.ext (h.compose_value (F.linear 2).func v.2.2.2)))

end
end Cotorsion.GBC.InternalModule.Complex.Hom
