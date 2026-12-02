import WvpCpc.GBC.InternalCategoryRing

namespace Cotorsion.GBC.BoundedGraph.Corner
open Wilson InverseSystem.Material InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h) {I X Y : M}
noncomputable section
open Classical

abbrev V (I : M) := ContractedMonoidRing.V N (monoidWithZero (h:=h) I)
abbrev H (X Y : M) := Vector N (graphHoms h X Y)
def idem (hx : r X (objects h I)) : V N I := generator N I (identity h X) (identity_mem h hx)

private def inc (X Y f : M) := Basis.ofArrow h (tag h X Y f)
private theorem inc_class (X Y : M) : h.ClassMap (inc (h:=h) X Y) :=
  ((h.classMap_const X).pair h ((h.classMap_const Y).pair h h.classMap_id)).comp h (Basis.ofArrow_class h)

private def incCode (X Y : M) := h.table (fun p => inc (h:=h) X Y (h.second p)) (h.classMap_second.comp h (inc_class X Y)) h.emptySet (graphHoms h X Y)
private theorem inc_val {f : M} (m : r f (graphHoms h X Y)) : h.value (incCode (h:=h) X Y) f=inc (h:=h) X Y f :=
  by simp only [incCode,h.table_val _ _ _ _ m,h.second_pair]

private theorem inc_func (hx : r X (objects h I)) (hy : r Y (objects h I)) : IsFunction r (graphHoms h X Y) (Basis.basis h I) (incCode (h:=h) X Y) := by
  obtain ⟨_,t,_⟩ := h.table_function (h.classMap_second.comp h (inc_class X Y)) h.emptySet (graphHoms h X Y)
  apply h.IsFunction_of_values t
  intro f hf
  change r (h.value (incCode (h:=h) X Y) f) _
  rw [inc_val hf]
  exact (Basis.mem_basis h).2 (Or.inr ⟨_,(tag_mem h).2 ⟨hx,hy,(mem_graphHoms h).1 hf⟩,rfl⟩)

def incl (hx : r X (objects h I)) (hy : r Y (objects h I)) : Map N (graphHoms h X Y) (Basis.basis h I) :=
  mapOfCode N (map_linear N (inc_func hx hy))

theorem incl_coded (hx : r X (objects h I)) (hy : r Y (objects h I)) : Coded N (incl N hx hy) := coded_mapOfCode N _

theorem incl_basis (hx : r X (objects h I)) (hy : r Y (objects h I)) (i : Point (r:=r) (graphHoms h X Y)) :
    incl N hx hy (basisVector N i)=generator N I (tag h X Y i.1) ((tag_mem h).2 ⟨hx,hy,(mem_graphHoms h).1 i.2⟩) := by
  apply Subtype.ext
  exact ((map_basis N (inc_func hx hy) i.2).trans (congrArg (basis N (Basis.basis h I)) (inc_val i.2))).trans (if_neg (Basis.ofArrow_ne_zero h _)).symm

private def projBasis (X Y u : M) := if u=Basis.one h then
    if X=Y then basis N (graphHoms h X Y) (h.identity (h.first X)) else FreeModule.zero N (graphHoms h X Y)
  else if source h (h.second u)=X ∧ target h (h.second u)=Y then basis N (graphHoms h X Y) (arrow h (h.second u)) else FreeModule.zero N (graphHoms h X Y)

private theorem proj_class (X Y : M) : h.ClassMap (projBasis N X Y) := by
  let s := h.classMap_second.comp h h.classMap_first
  let t := h.classMap_second.comp h (h.classMap_second.comp h h.classMap_first)
  let a := h.classMap_second.comp h (h.classMap_second.comp h h.classMap_second)
  have c := Model.ClassMap.ite h (h.class_conj (s.equalizer h (h.classMap_const X)) (t.equalizer h (h.classMap_const Y)))
    (basis_class N (h.classMap_const (graphHoms h X Y)) a) (h.classMap_const (FreeModule.zero N (graphHoms h X Y)))
  have oc := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const (Basis.one h)))
    (h.classMap_const (if X=Y then basis N (graphHoms h X Y) (h.identity (h.first X)) else FreeModule.zero N (graphHoms h X Y))) c
  simpa only [projBasis,Set.mem_inter_iff,Set.mem_setOf_eq,Function.comp_def,id_eq,s,t,a,source,target,arrow] using oc

private def projCode (I X Y : M) := h.table (fun p => projBasis N X Y (h.second p)) (h.classMap_second.comp h (proj_class N X Y)) h.emptySet (Basis.basis h I)

private theorem proj_val {u : M} (m : r u (Basis.basis h I)) : h.value (projCode N I X Y) u=projBasis N X Y u :=
  by simp only [projCode,h.table_val _ _ _ _ m,h.second_pair]

private theorem proj_func (hx : r X (objects h I)) (_hy : r Y (objects h I)) : IsFunction r (Basis.basis h I) (coefficients N (graphHoms h X Y)) (projCode N I X Y) := by
  obtain ⟨_,t,_⟩ := h.table_function (h.classMap_second.comp h (proj_class N X Y)) h.emptySet (Basis.basis h I)
  apply h.IsFunction_of_values t
  intro u hu
  change r (h.value (projCode N I X Y) u) _
  rw [proj_val N (X:=X) (Y:=Y) hu]
  rcases (Basis.mem_basis h).1 hu with rfl|⟨f,hf,rfl⟩
  · simp only [projBasis,ite_true]
    split_ifs with e
    · subst Y
      exact basis_mem N ((mem_graphHoms h).2 (IsGraphHom.id _ ((mem_objects h).1 hx).2))
    · exact zero_mem N _
  · obtain ⟨U,_,V,_,g,hg,rfl⟩ := (mem_arrows h).1 hf
    simp only [projBasis,Basis.ofArrow_ne_one,ite_false]
    simp only [Basis.ofArrow,h.second_pair,source_tag,target_tag,arrow_tag]
    split_ifs with e
    · exact basis_mem N ((mem_graphHoms h).2 (e.1 ▸ e.2 ▸ hg))
    · exact zero_mem N _

def proj (hx : r X (objects h I)) (hy : r Y (objects h I)) : Map N (Basis.basis h I) (graphHoms h X Y) :=
  mapOfCode N ((lift_spec N (module N _) (proj_func N hx hy)).1)

theorem proj_coded (hx : r X (objects h I)) (hy : r Y (objects h I)) : Coded N (proj N hx hy) := coded_mapOfCode N _

private theorem proj_basis (hx : r X (objects h I)) (hy : r Y (objects h I)) (u : Point (r:=r) (Basis.basis h I)) :
    (proj N hx hy (basisVector N u)).1=projBasis N X Y u.1 :=
  ((lift_spec N (module N _) (proj_func N hx hy)).2 _ u.2).trans (proj_val N u.2)

private theorem generator_eq_basis {f : M} (hf : r f (arrows h I)) :
    generator N I f hf=basisVector N (I:=Basis.basis h I) ⟨Basis.ofArrow h f,(Basis.mem_basis h).2 (Or.inr ⟨_,hf,rfl⟩)⟩ :=
  Subtype.ext (if_neg (Basis.ofArrow_ne_zero h f))

theorem proj_incl (hx : r X (objects h I)) (hy : r Y (objects h I)) (v : H N X Y) : proj N hx hy (incl N hx hy v)=v := by
  apply LinearMap.congr_fun (((proj_coded N hx hy).comp N (incl_coded N hx hy)).ext N (coded_id N _) ?_) v
  intro i
  change proj N hx hy (incl N hx hy (basisVector N i))=basisVector N i
  rw [incl_basis,generator_eq_basis]
  apply Subtype.ext
  refine (proj_basis N hx hy _).trans ?_
  change projBasis N X Y (Basis.ofArrow h (tag h X Y i.1))=_
  simp only [projBasis,Basis.ofArrow_ne_one,ite_false]
  simp only [Basis.ofArrow,h.second_pair,source_tag,target_tag,arrow_tag,and_self,ite_true]
  rfl

theorem generator_idem (hx : r X (objects h I)) {s : M} (hs : r s (arrows h I)) :
    (categoryAlgebra N I).B.op (generator N I s hs) (idem N hx)=if source h s=X then generator N I s hs else 0 := by
  by_cases e : source h s=X
  · subst X
    rw [if_pos rfl]
    exact (generator_mul N I (identity_mem h hx) hs (target_tag h _ _ _)).trans (Subtype.ext (congrArg (fun t => ContractedMonoidRing.elem N (monoidWithZero (h:=h) I) (Basis.ofArrow h t)) (id_comp h hs)))
  · rw [if_neg e]
    exact generator_mul_zero N I (identity_mem h hx) hs (by simpa only [identity,target_tag] using (Ne.symm (show source h s ≠ X from e)))

theorem idem_generator (hy : r Y (objects h I)) {s : M} (hs : r s (arrows h I)) :
    (categoryAlgebra N I).B.op (idem N hy) (generator N I s hs)=if target h s=Y then generator N I s hs else 0 := by
  by_cases e : target h s=Y
  · subst Y
    rw [if_pos rfl]
    exact (generator_mul N I hs (identity_mem h hy) (source_tag h _ _ _).symm).trans (Subtype.ext (congrArg (fun t => ContractedMonoidRing.elem N (monoidWithZero (h:=h) I) (Basis.ofArrow h t)) (comp_id h hs)))
  · rw [if_neg e]
    exact generator_mul_zero N I hs (identity_mem h hy) (by simpa only [identity,source_tag] using e)

private theorem proj_generator (hx : r X (objects h I)) (hy : r Y (objects h I)) {f : M} (hf : r f (arrows h I)) :
    (proj N hx hy (generator N I f hf)).1=
      if source h f=X ∧ target h f=Y then basis N (graphHoms h X Y) (arrow h f) else FreeModule.zero N (graphHoms h X Y) := by
  rw [generator_eq_basis]
  refine (proj_basis N hx hy _).trans ?_
  change projBasis N X Y (Basis.ofArrow h f)=_
  simp only [projBasis,Basis.ofArrow_ne_one,ite_false]
  simp only [Basis.ofArrow,h.second_pair]

private theorem proj_unit (hx : r X (objects h I)) (hy : r Y (objects h I)) :
    (proj N hx hy (ContractedMonoidRing.Algebra.unit (N:=N) (S:=monoidWithZero (h:=h) I))).1=
      if X=Y then basis N (graphHoms h X Y) (h.identity (h.first X)) else FreeModule.zero N (graphHoms h X Y) := by
  let S := monoidWithZero (h:=h) I
  let i : Point (r:=r) S.basis := ⟨S.one,S.one_mem⟩
  rw [show ContractedMonoidRing.Algebra.unit (N:=N) (S:=S)=basisVector N i from ContractedMonoidRing.vector_basis N S i _]
  refine (proj_basis N hx hy _).trans ?_
  change projBasis N X Y (Basis.one h)=_
  simp only [projBasis,ite_true]

/-- The image of the projection onto the free group on graph maps is the idempotent corner. -/
theorem incl_proj (hx : r X (objects h I)) (hy : r Y (objects h I)) (u : V N I) :
    incl N hx hy (proj N hx hy u)=(categoryAlgebra N I).B.op (idem N hy) ((categoryAlgebra N I).B.op u (idem N hx)) := by
  let B := (categoryAlgebra N I).B
  apply LinearMap.congr_fun (((incl_coded N hx hy).comp N (proj_coded N hx hy)).ext N ((B.right (idem N hy)).comp N (B.left (idem N hx))) ?_) u
  intro i
  change incl N hx hy (proj N hx hy (basisVector N i))=(categoryAlgebra N I).B.op (idem N hy) ((categoryAlgebra N I).B.op (basisVector N i) (idem N hx))
  obtain ⟨i,hi⟩ := i
  rcases (Basis.mem_basis h).1 hi with rfl|⟨f,hf,rfl⟩
  · let i : Point (r:=r) (Basis.basis h I) := ⟨Basis.one h,hi⟩
    let unit := ContractedMonoidRing.Algebra.unit (N:=N) (S:=monoidWithZero (h:=h) I)
    have ei : basisVector N i = unit := (ContractedMonoidRing.vector_basis N (monoidWithZero (h:=h) I) i _).symm
    change incl N hx hy (proj N hx hy (basisVector N i))=_
    rw [ei,(categoryAlgebra N I).one_mul]
    have a := proj_unit N hx hy
    rw [show idem N hx=generator N I (identity h X) (identity_mem h hx) from rfl,idem_generator]
    simp only [identity,target_tag]
    by_cases e : X=Y
    · subst Y
      let j : Point (r:=r) (graphHoms h X X) := ⟨h.identity (h.first X),(mem_graphHoms h).2 (IsGraphHom.id _ ((mem_objects h).1 hx).2)⟩
      have q : proj N hx hy unit=basisVector N j := Subtype.ext (a.trans (if_pos rfl))
      rw [q,if_pos rfl,incl_basis]
    · have q : proj N hx hy unit=0 := Subtype.ext (a.trans (if_neg e))
      rw [q,map_zero,if_neg e]
  · let i : Point (r:=r) (Basis.basis h I) := ⟨Basis.ofArrow h f,hi⟩
    have ei : basisVector N i=generator N I f hf := (generator_eq_basis N hf).symm
    change incl N hx hy (proj N hx hy (basisVector N i))=_
    rw [ei,generator_idem]
    have q := proj_generator N hx hy hf
    by_cases s : source h f=X
    · rw [if_pos s,idem_generator]
      by_cases t : target h f=Y
      · obtain ⟨A,hA,C,hC,g,hg,rfl⟩ := (mem_arrows h).1 hf
        simp only [source_tag,target_tag] at s t
        subst A
        subst C
        let j : Point (r:=r) (graphHoms h X Y) := ⟨g,(mem_graphHoms h).2 hg⟩
        have z : proj N hx hy (generator N I _ hf)=basisVector N j := Subtype.ext (q.trans (by simp only [source_tag,target_tag,arrow_tag,and_self,ite_true]; rfl))
        rw [z,incl_basis]
        simp only [target_tag,ite_true]
        rfl
      · have z : proj N hx hy (generator N I _ hf)=0 := Subtype.ext (q.trans (if_neg (fun p => t p.2)))
        rw [z,map_zero,if_neg t]
    · have z : proj N hx hy (generator N I _ hf)=0 := Subtype.ext (q.trans (if_neg (fun p => s p.1)))
      rw [z,map_zero,if_neg s,map_zero]

theorem existsUnique_coefficients (hx : r X (objects h I)) (hy : r Y (objects h I)) (u : V N I) :
    (∃! v : H N X Y, incl N hx hy v=u) ↔ (categoryAlgebra N I).B.op (idem N hy) ((categoryAlgebra N I).B.op u (idem N hx))=u := by
  constructor
  · rintro ⟨v,rfl,_⟩
    rw [← incl_proj,proj_incl]
  · intro eq
    refine ⟨proj N hx hy u,(incl_proj N hx hy u).trans eq,fun y e => ?_⟩
    exact (proj_incl N hx hy y).symm.trans (congrArg (proj N hx hy) e)

end
end Cotorsion.GBC.BoundedGraph.Corner
