import WvpCpc.GBC.ComplexDegreewise
import WvpCpc.Triangular.FullyFaithful

namespace Cotorsion.GBC.InternalModule.Complex
open CategoryTheory MulOpposite
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable (A : RingAxioms h R)
def pointsPresentation {X : Fields M} (B : RightModule h R X) : PointPresentation (ringPresentation A) X (pointModule A B) where
  val := Subtype.val
  inj := Subtype.val_injective
  members x := ⟨fun m => ⟨⟨x,m⟩,rfl⟩,fun ⟨v,e⟩ => e ▸ v.2⟩
  zero := rfl
  add _ _ := rfl
  smul _ _ := rfl

variable {K L : Complex h R}
def component (g : K.points A ⟶ L.points A) (i : Fin 3) : pointModule A (K.term_module i) ⟶ pointModule A (L.term_module i) := by
  exact Fin.cases g.τ₁ (Fin.cases g.τ₂ (Fin.cases g.τ₃ (fun j => j.elim0))) i

def inclusionTuple (i : Fin 3) (x : pointModule A (K.term_module i)) : Triangular.Total (K.points A) := by
  revert x
  exact Fin.cases (fun x => (x,0,0)) (Fin.cases (fun x => (0,x,0)) (Fin.cases (fun x => (0,0,x)) (fun j => j.elim0))) i

theorem encode_inclusion (i : Fin 3) (x : pointModule A (K.term_module i)) :
    K.encodeTuple A (inclusionTuple A i x)=K.insert i x.1 := by
  apply congrArg h.tupleCode
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem slice_map (g : K.points A ⟶ L.points A) (i : Fin 3) (x : pointModule A (K.term_module i)) :
    h.tupleEntry i (L.encodeTuple A (((Triangular.complexToModule A.Elements).map g).hom (inclusionTuple A i x)))=((component A g i).hom x).1 := by
  rw [encodeTuple,h.tupleEntry_code]
  fin_cases i <;> rfl

theorem insert_class (i : Fin 3) : h.ClassMap (K.insert i) := by
  apply h.classMap_tupleCode
  intro j
  by_cases e : j=i
  · simpa only [if_pos e] using h.classMap_id
  · simpa only [if_neg e] using h.classMap_const (K.term j 1)

private def slice (t : M) (i : Fin 3) := h.table _ (h.classMap_second.comp h ((((h.classMap_const t).apply h (insert_class (K:=K) i)).comp h (h.classMap_tupleEntry i)))) h.emptySet (K.term i 0)
private theorem slice_value {t x : M} {i : Fin 3} (mx : r x (K.term i 0)) : h.value (slice (K:=K) t i) x=h.tupleEntry i (h.value t (K.insert i x)) := by
  simp only [slice,h.table_val _ _ _ _ mx,Function.comp_apply,h.second_pair]

include A in
theorem existsUnique_map {t : M} (U : Linear h (TriangularRing.fields (h:=h) R 0) K.total L.total t) : ∃! F : Hom K L, F.totalMap=t := by
  let T := Triangular.complexToModule A.Elements
  let u : T.obj (K.points A) ⟶ T.obj (L.points A) := ModuleCat.ofHom ((K.presentation A).nativeMap (L.presentation A) U)
  obtain ⟨g,mg⟩ := T.map_surjective u
  have ev (v : Triangular.Total (K.points A)) : h.value t (K.encodeTuple A v)=L.encodeTuple A ((T.map g).hom v) :=
    ((K.presentation A).nativeMap_value (L.presentation A) U v).symm.trans (congrArg (fun m : T.obj _ ⟶ T.obj _=>L.encodeTuple A (m.hom v)) mg.symm)
  have es (i : Fin 3) (x : pointModule A (K.term_module i)) :
      h.value (slice (K:=K) t i) x.1=((component A g i).hom x).1 :=
    (slice_value x.2).trans ((congrArg (h.tupleEntry i) ((congrArg (h.value t) (encode_inclusion A i x).symm).trans (ev _))).trans (slice_map A g i x))
  have lin (i : Fin 3) : Linear h (R 0) (K.term i) (L.term i) (slice (K:=K) t i) := by
    obtain ⟨_,fn,_⟩ := h.table_function (h.classMap_second.comp h ((((h.classMap_const t).apply h (insert_class (K:=K) i)).comp h (h.classMap_tupleEntry i)))) h.emptySet (K.term i 0)
    exact (pointsPresentation A (K.term_module i)).material_linear (pointsPresentation A (L.term_module i)) (component A g i).hom fn (es i)
  let F : Hom K L := {
    map := slice (K:=K) t
    linear := lin
    comm₁₂ := fun x mx => (congrArg (h.value L.f) (es 0 ⟨x,mx⟩)).trans ((congrArg (fun u : (K.points A).X₁ ⟶ (L.points A).X₂ => (u.hom ⟨x,mx⟩).1) g.comm₁₂).trans (es 1 ⟨_,h.value_mem K.lf.func mx⟩).symm)
    comm₂₃ := fun x mx => (congrArg (h.value L.g) (es 1 ⟨x,mx⟩)).trans ((congrArg (fun u : (K.points A).X₂ ⟶ (L.points A).X₃ => (u.hom ⟨x,mx⟩).1) g.comm₂₃).trans (es 2 ⟨_,h.value_mem K.lg.func mx⟩).symm) }
  refine ⟨F,h.function_ext (F.totalMap_linear A).func U.func (fun x mx => ?_),?_⟩
  · obtain ⟨v,rfl⟩ := (K.mem_total A _).1 mx
    apply (F.totalMap_encode A v).trans
    apply Eq.trans _ (ev v).symm
    exact congrArg (L.encodeTuple A) (Prod.ext (Subtype.ext (es 0 v.1)) (Prod.ext (Subtype.ext (es 1 v.2.1)) (Subtype.ext (es 2 v.2.2))))
  · intro E eq
    apply Hom.ext
    intro i
    apply h.function_ext (E.linear i).func (F.linear i).func
    intro x mx
    exact (congrArg (h.value (E.map i)) (K.entry_insert i x)).symm.trans ((E.entry (K.insert_mem mx) i).symm.trans ((congrArg (fun k=>h.tupleEntry i (h.value k (K.insert i x))) eq).trans (slice_value mx).symm))

end
end Cotorsion.GBC.InternalModule.Complex
