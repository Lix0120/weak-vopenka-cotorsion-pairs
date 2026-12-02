import WvpCpc.GBC.ComplexOfModule
import WvpCpc.GBC.ComplexTotal
import WvpCpc.GBC.EndSections

namespace Cotorsion.GBC.InternalModule.Complex.Pieces
open CategoryTheory MulOpposite
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable (A : RingAxioms h R) {X : Fields M} (B : RightModule h (TriangularRing.fields (h:=h) R) X)

def projectedTuple (X : Fields M) (x : M) := h.tupleCode (fun i : Fin 3 => h.bin (X 3) (idempotent A i) x)
theorem projectedTuple_class : h.ClassMap (projectedTuple A X) := h.classMap_tupleCode (fun i => ((h.classMap_const (X 3)).apply h (h.classMap_const (idempotent A i))).apply h h.classMap_id)
def split (X : Fields M) := h.table _ (h.classMap_second.comp h (projectedTuple_class A (X:=X))) h.emptySet (X 0)
theorem split_value {x : M} (mx : r x (X 0)) : h.value (split A X) x=projectedTuple A X x := by simp only [split,h.table_val _ _ _ _ mx,Function.comp_apply,h.second_pair]

def nativeChain := ((Triangular.complexToModule A.Elements).map (chain A B)).hom
theorem nativeChain_bijective : Function.Bijective (nativeChain A B) := by
  constructor
  · intro x y e
    exact Prod.ext ((termEquiv A B 0).injective (congrArg Prod.fst e)) (Prod.ext ((termEquiv A B 1).injective (congrArg (fun t=>t.2.1) e)) ((termEquiv A B 2).injective (congrArg (fun t=>t.2.2) e)))
  · intro x
    exact ⟨((termEquiv A B 0).symm x.1,(termEquiv A B 1).symm x.2.1,(termEquiv A B 2).symm x.2.2),Prod.ext ((termEquiv A B 0).apply_symm_apply x.1) (Prod.ext ((termEquiv A B 1).apply_symm_apply x.2.1) ((termEquiv A B 2).apply_symm_apply x.2.2))⟩

def nativeSplit := (nativeChain A B).comp (Triangular.splitMap ((triangularPresentation A).bundle B))
theorem nativeSplit_bijective : Function.Bijective (nativeSplit A B) := (nativeChain_bijective A B).comp (Triangular.splitMap_bijective _)

theorem split_encode (x : (triangularPresentation A).bundle B) : h.value (split A X) x.1=(complex A B).encodeTuple A (nativeSplit A B x) := by
  rw [split_value A x.2]
  apply congrArg h.tupleCode
  funext i
  fin_cases i <;> rfl

theorem split_linear : Linear h (TriangularRing.fields (h:=h) R 0) X (complex A B).total (split A X) := by
  obtain ⟨_,fn,_⟩ := h.table_function (h.classMap_second.comp h (projectedTuple_class A (X:=X))) h.emptySet (X 0)
  exact ((triangularPresentation A).pointPresentation B).material_linear ((complex A B).presentation A) (nativeSplit A B) fn (split_encode A B)

theorem exists_total_iso : ∃ f g, Linear h (TriangularRing.fields (h:=h) R 0) X (complex A B).total f ∧
    Linear h (TriangularRing.fields (h:=h) R 0) (complex A B).total X g ∧
    (∀ x, r x (X 0) → h.value g (h.value f x)=x) ∧ ∀ v, r v ((complex A B).total 0) → h.value f (h.value g v)=v := by
  let K := complex A B
  have sf := split_linear A B
  have onto (v : M) (mv : r v (K.total 0)) : ∃ x, r x (X 0) ∧ h.value (split A X) x=v := by
    obtain ⟨w,rfl⟩ := (K.mem_total A _).1 mv
    obtain ⟨x,ex⟩ := (nativeSplit_bijective A B).2 w
    exact ⟨x.1,x.2,(split_encode A B x).trans (congrArg (K.encodeTuple A) ex)⟩
  have one (x : M) (mx : r x (X 0)) (y : M) (my : r y (X 0)) (eq : h.value (split A X) x=h.value (split A X) y) : x=y :=
    congrArg Subtype.val ((nativeSplit_bijective A B).1 ((K.presentation A).inj ((split_encode A B ⟨x,mx⟩).symm.trans (eq.trans (split_encode A B ⟨y,my⟩)))))
  obtain ⟨g,lg,gs,sg⟩ := sf.inverse B (K.total_module A) onto one
  exact ⟨_,_,sf,lg,gs,sg⟩

end
end Cotorsion.GBC.InternalModule.Complex.Pieces
