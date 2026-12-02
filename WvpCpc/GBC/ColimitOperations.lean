import WvpCpc.GBC.ColimitRepresentatives
import WvpCpc.GBC.BinaryTables

namespace Cotorsion.GBC.InternalModule.DirectFamily
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (D : DirectFamily h)
noncomputable section

def zero (t : M) := D.ι t (chosenMember h (D.index t)) (D.obj t (chosenMember h (D.index t)) 1)

def sumValue (t u v : M) :=
  let i := D.upper t (repIndex h u) (repIndex h v)
  let x := h.value (D.map t (repIndex h u) i) (repValue h u)
  let y := h.value (D.map t (repIndex h v) i) (repValue h v)
  D.ι t i (h.bin (D.obj t i 2) x y)

def scalarValue (t a v : M) := D.ι t (repIndex h v) (h.bin (D.obj t (repIndex h v) 3) a (repValue h v))

theorem zero_class : h.ClassMap D.zero :=
  let ci := D.index_class.comp h chosenMember_class
  D.ι_class h.classMap_id ci (D.obj_class 1 h.classMap_id ci)

theorem sumValue_class {t u v : M → M} (ct : h.ClassMap t) (cu : h.ClassMap u) (cv : h.ClassMap v) :
    h.ClassMap (fun p => D.sumValue (t p) (u p) (v p)) := by
  have pi := (cu.comp h chosenMember_class).comp h h.classMap_first
  have px := (cu.comp h chosenMember_class).comp h h.classMap_second
  have qi := (cv.comp h chosenMember_class).comp h h.classMap_first
  have qx := (cv.comp h chosenMember_class).comp h h.classMap_second
  have cl := D.upper_class ct pi qi
  exact D.ι_class ct cl (((D.obj_class 2 ct cl).apply h ((D.map_class ct pi cl).apply h px)).apply h ((D.map_class ct qi cl).apply h qx))

theorem scalarValue_class {t a v : M → M} (ct : h.ClassMap t) (ca : h.ClassMap a) (cv : h.ClassMap v) :
    h.ClassMap (fun p => D.scalarValue (t p) (a p) (v p)) := by
  have ci := (cv.comp h chosenMember_class).comp h h.classMap_first
  exact D.ι_class ct ci (((D.obj_class 3 ct ci).apply h ca).apply h ((cv.comp h chosenMember_class).comp h h.classMap_second))

def add (t : M) := h.binaryTable (D.sumValue_class (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second)
  (X:=D.colimit) D.colimit_class t
def smul (R : RingFields M) (t : M) := h.binaryTable (D.scalarValue_class (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second)
  (X:=fun _ => R 0) D.colimit_class t

def fields (R : RingFields M) (t : M) : Fields M := ![D.colimit t,D.zero t,D.add t,D.smul R t]

theorem fields_class (R : RingFields M) (n : Fin 4) : h.ClassMap (fun t => D.fields R t n) := by
  fin_cases n
  · exact D.colimit_class
  · exact D.zero_class
  · exact h.classMap_binaryTable _ D.colimit_class D.colimit_class
  · exact h.classMap_binaryTable _ (h.classMap_const _) D.colimit_class

variable {D} {R : RingFields M} {t : M} (G : D.Diagram R t)
include G

private theorem agree_later {i j l w x y : M} (hi : r i (D.index t)) (hj : r j (D.index t)) (hl : r l (D.index t)) (hw : r w (D.index t))
    (il : SubsetOf r i l) (jl : SubsetOf r j l) (lw : SubsetOf r l w) (mx : r x (D.obj t i 0)) (my : r y (D.obj t j 0))
    (eq : h.value (D.map t i l) x=h.value (D.map t j l) y) : h.value (D.map t i w) x=h.value (D.map t j w) y :=
  (G.comp _ hi _ hl _ hw il lw _ mx).symm.trans ((congrArg (h.value (D.map t l w)) eq).trans (G.comp _ hj _ hl _ hw jl lw _ my))

/-- Both pairs of representatives agree at one common stage. -/
theorem two_agree {i j x x' y y' : M} (hi : r i (D.index t)) (hj : r j (D.index t))
    (mx : r x (D.obj t i 0)) (mx' : r x' (D.obj t j 0)) (my : r y (D.obj t i 0)) (my' : r y' (D.obj t j 0))
    (ex : D.ι t i x=D.ι t j x') (ey : D.ι t i y=D.ι t j y') :
    ∃ w, r w (D.index t) ∧ SubsetOf r i w ∧ SubsetOf r j w ∧ h.value (D.map t i w) x=h.value (D.map t j w) x' ∧
      h.value (D.map t i w) y=h.value (D.map t j w) y' := by
  obtain ⟨a,ha,ia,ja,e⟩ := (ι_eq_iff G hi mx hj mx').1 ex
  obtain ⟨b,hb,ib,jb,d⟩ := (ι_eq_iff G hi my hj my').1 ey
  obtain ⟨w,hw,aw,bw⟩ := G.directed _ ha _ hb
  exact ⟨w,hw,fun z hz => aw z (ia z hz),fun z hz => aw z (ja z hz),
    agree_later G hi hj ha hw ia ja aw mx mx' e,agree_later G hi hj hb hw ib jb bw my my' d⟩

theorem zero_ι {i : M} (hi : r i (D.index t)) : D.zero t=D.ι t i (D.obj t i 1) := by
  have hj := chosenMember_mem (h:=h) G.nonempty
  obtain ⟨l,hl,jl,il⟩ := G.directed _ hj _ hi
  apply (ι_eq_iff G hj (G.module _ hj).zero_mem hi (G.module i hi).zero_mem).2
  exact ⟨l,hl,jl,il,((G.linear _ hj _ hl jl).map_zero h (G.module _ hj) (G.module _ hl)).trans
    ((G.linear _ hi _ hl il).map_zero h (G.module _ hi) (G.module _ hl)).symm⟩

theorem scalarValue_ι {i a x : M} (hi : r i (D.index t)) (ma : r a (R 0)) (mx : r x (D.obj t i 0)) :
    D.scalarValue t a (D.ι t i x)=D.ι t i (h.bin (D.obj t i 3) a x) := by
  let u := D.ι t i x
  obtain ⟨hj,my,e⟩ := representation G (D.ι_mem hi mx)
  obtain ⟨l,hl,il,jl,eq⟩ := (ι_eq_iff G hi mx hj my).1 e
  apply (ι_eq_iff G hj (h.bin_mem (G.module _ hj).smul_func ma my) hi (h.bin_mem (G.module _ hi).smul_func ma mx)).2
  refine ⟨l,hl,jl,il,?_⟩
  exact ((G.linear _ hj _ hl jl).map_smul _ ma _ my).trans ((congrArg (h.bin (D.obj t l 3) a) eq.symm).trans
    ((G.linear _ hi _ hl il).map_smul _ ma _ mx).symm)

theorem sumValue_ι {i x y : M} (hi : r i (D.index t)) (mx : r x (D.obj t i 0)) (my : r y (D.obj t i 0)) :
    D.sumValue t (D.ι t i x) (D.ι t i y)=D.ι t i (h.bin (D.obj t i 2) x y) := by
  let u := D.ι t i x
  let v := D.ι t i y
  let j := D.upper t (repIndex h u) (repIndex h v)
  obtain ⟨hu0,mu0,eu⟩ := representation G (D.ι_mem hi mx)
  obtain ⟨hv0,mv0,ev⟩ := representation G (D.ι_mem hi my)
  obtain ⟨hj,uj,vj⟩ := upper_spec G hu0 hv0
  let a := h.value (D.map t (repIndex h u) j) (repValue h u)
  let b := h.value (D.map t (repIndex h v) j) (repValue h v)
  have ma : r a (D.obj t j 0) := h.value_mem (G.linear _ hu0 _ hj uj).func mu0
  have mb : r b (D.obj t j 0) := h.value_mem (G.linear _ hv0 _ hj vj).func mv0
  have ax : D.ι t j a=u := (ι_map G hu0 hj uj mu0).trans eu.symm
  have by' : D.ι t j b=v := (ι_map G hv0 hj vj mv0).trans ev.symm
  obtain ⟨l,hl,jl,il,ea,eb⟩ := two_agree G hj hi ma mx mb my ax by'
  apply (ι_eq_iff G hj (h.bin_mem (G.module _ hj).add_func ma mb) hi (h.bin_mem (G.module _ hi).add_func mx my)).2
  refine ⟨l,hl,jl,il,?_⟩
  exact ((G.linear _ hj _ hl jl).map_add _ ma _ mb).trans ((congrArg₂ (h.bin (D.obj t l 2)) ea eb).trans
    ((G.linear _ hi _ hl il).map_add _ mx _ my).symm)

theorem add_ι {i x y : M} (hi : r i (D.index t)) (mx : r x (D.obj t i 0)) (my : r y (D.obj t i 0)) :
    h.bin (D.add t) (D.ι t i x) (D.ι t i y)=D.ι t i (h.bin (D.obj t i 2) x y) := by
  rw [add,h.binaryTable_val _ _ (D.ι_mem hi mx) (D.ι_mem hi my)]
  simpa only [Function.comp_apply,h.first_pair,h.second_pair] using sumValue_ι G hi mx my

theorem smul_ι {i x a : M} (hi : r i (D.index t)) (ma : r a (R 0)) (mx : r x (D.obj t i 0)) :
    h.bin (D.smul R t) a (D.ι t i x)=D.ι t i (h.bin (D.obj t i 3) a x) := by
  rw [smul,h.binaryTable_val _ _ ma (D.ι_mem hi mx)]
  simpa only [Function.comp_apply,h.first_pair,h.second_pair] using scalarValue_ι G hi ma mx

end
end Cotorsion.GBC.InternalModule.DirectFamily
