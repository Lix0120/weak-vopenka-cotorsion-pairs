import WvpCpc.GBC.CoherentEndMaps

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson Coded
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable {R : RingFields M} {U X : Fields M}

/-- A direct summand of U is absorbed by an infinite direct sum of copies of U. -/
theorem absorb_of_shift (N : NaturalNumbers h) (ring : RingAxioms h R) (A : RightModule h R X) (B : RightModule h R U)
    {I : M} (S : Shift h I) {i p : M} (inc : Linear h (R 0) X U i) (proj : Linear h (R 0) U X p)
    (split : h.compose i p=h.identity (X 0)) (P : Product (h:=h) R X (DirectSum.fields N I R U)) :
    ∃ f g, Linear h (R 0) P.obj (DirectSum.fields N I R U) f ∧ Linear h (R 0) (DirectSum.fields N I R U) P.obj g ∧
      h.compose f g=h.identity (P.obj 0) ∧ h.compose g f=h.identity (DirectSum.carrier N I U) := by
  let D := DirectSum.module N B ring (I:=I)
  let j : Coded A B := ⟨i,inc⟩
  let t : Coded B A := ⟨p,proj⟩
  have tj (x : A.toAdditive.Element) : t.eval (j.eval x)=x := Subtype.ext
    ((h.compose_value inc.func x.2).symm.trans ((congrArg (h.value · x.1) split).trans (h.identity_value x.2)))
  let e := j.comp t
  let q := (Coded.id B).plus e.neg
  let E : Coded D D := diagonal N ring e
  let Q : Coded D D := diagonal N ring q
  let l := left N ring S B
  let u := right N ring S B
  let a := fst P A
  let b := snd P D
  let o := insert N ring B S.head_mem
  let k := atCoord N ring B S.head_mem
  let F := (Q.comp b).plus (((o.comp j).comp a).plus ((u.comp E).comp b))
  let G := pair P (t.comp k) (Q.plus (l.comp E))
  let J := {i : M // r i I}
  let c (i : J) := (atCoord N ring B i.2).eval
  let O : J := ⟨S.head,S.head_mem⟩
  let s (i : J) : J := ⟨S.next i.1,S.next_mem i.1 i.2⟩
  let d (i : J) : J := ⟨S.prev i.1,S.prev_mem i.1 i.2⟩
  have ds (i : J) : d (s i)=i := Subtype.ext (S.prev_next i.1 i.2)
  have sd (i : J) (n : i≠O) : s (d i)=i := Subtype.ext (S.next_prev i.1 i.2 (fun eq=>n (Subtype.ext eq)))
  have sn (i : J) : s i≠O := fun eq => S.next_ne _ i.2 (congrArg Subtype.val eq)
  have e_eq (y : B.toAdditive.Element) : e.eval y=j.eval (t.eval y) := eval_comp j t y
  have q_eq (y : B.toAdditive.Element) : q.eval y=y-j.eval (t.eval y) := by simp only [q,e,eval_plus,eval_id,eval_neg,eval_comp,sub_eq_add_neg]
  have tQ (y : B.toAdditive.Element) : t.eval (q.eval y)=0 := by rw [q_eq,map_sub,tj,sub_self]
  have qj (y : A.toAdditive.Element) : q.eval (j.eval y)=0 := by rw [q_eq,tj,sub_self]
  have qq (y : B.toAdditive.Element) : q.eval (q.eval y)=q.eval y := by rw [q_eq (q.eval y),tQ,map_zero,sub_zero]
  have sum (y : B.toAdditive.Element) : q.eval y+j.eval (t.eval y)=y := by rw [q_eq,sub_add_cancel]
  have Fval (v : P.module.toAdditive.Element) (i : J) : c i (F.eval v)=q.eval (c i (b.eval v)) +
      (if i=O then j.eval (a.eval v) else j.eval (t.eval (c (d i) (b.eval v)))) := by
    change (atCoord N ring B i.2).eval (F.eval v)=_
    simp only [F,eval_plus,eval_comp,map_add,Q,E,o,u,coord_diagonal,coord_insert,coord_right]
    by_cases eq : i=O
    · subst i
      simp only [O,if_pos rfl,ite_true,add_zero]
      rfl
    · have ne : i.1≠S.head := fun en=>eq (Subtype.ext en)
      simp only [ne,Ne.symm ne,eq,ite_false,zero_add,coord_diagonal,e_eq]
      rfl
  have Gfst (v : D.toAdditive.Element) : a.eval (G.eval v)=t.eval (c O v) := by
    simp only [G,a,eval_pair_fst,eval_comp]; rfl
  have Gsnd (v : D.toAdditive.Element) (i : J) : c i (b.eval (G.eval v))=q.eval (c i v)+j.eval (t.eval (c (s i) v)) := by
    change (atCoord N ring B i.2).eval ((snd P D).eval (G.eval v))=_
    simp only [G,eval_pair_snd,eval_plus,eval_comp,map_add,Q,E,l,coord_diagonal,coord_left,e_eq]
    rfl
  have rt (v : P.module.toAdditive.Element) : G.eval (F.eval v)=v := by
    apply prod_ext P A D
    · change a.eval (G.eval (F.eval v))=_
      rw [Gfst,Fval,if_pos rfl,map_add,tQ,tj,zero_add]
    · apply coord_ext N ring B
      intro ix mix
      let i : J := ⟨ix,mix⟩
      change c i (b.eval (G.eval (F.eval v)))=c i (b.eval v)
      rw [Gsnd,Fval,Fval,if_neg (sn i),ds]
      simp only [map_add,tQ,tj,zero_add,qq]
      by_cases eq : i=O
      · rw [if_pos eq,qj,add_zero,sum]
      · rw [if_neg eq,qj,add_zero,sum]
  have tr (v : D.toAdditive.Element) : F.eval (G.eval v)=v := by
    apply coord_ext N ring B
    intro ix mix
    let i : J := ⟨ix,mix⟩
    change c i (F.eval (G.eval v))=c i v
    rw [Fval,Gsnd,map_add,qq,qj,add_zero,Gfst]
    by_cases eq : i=O
    · rw [eq,if_pos rfl,sum]
    · rw [if_neg eq,Gsnd,map_add,tQ,tj,zero_add,sd i eq,sum]
  refine ⟨F.code,G.code,F.linear,G.linear,h.function_ext (h.compose_function F.linear.func G.linear.func) (h.identity_function _) ?_,
    h.function_ext (h.compose_function G.linear.func F.linear.func) (h.identity_function _) ?_⟩
  · exact fun x mx => (h.compose_value F.linear.func mx).trans ((congrArg Subtype.val (rt ⟨x,mx⟩)).trans (h.identity_value mx).symm)
  · exact fun x mx => (h.compose_value G.linear.func mx).trans ((congrArg Subtype.val (tr ⟨x,mx⟩)).trans (h.identity_value mx).symm)

theorem absorb (N : NaturalNumbers h) (ring : RingAxioms h R) (A : RightModule h R X) (B : RightModule h R U)
    {I n i p : M} (inf : Injection h N.set I n) (inc : Linear h (R 0) X U i) (proj : Linear h (R 0) U X p)
    (split : h.compose i p=h.identity (X 0)) (P : Product (h:=h) R X (DirectSum.fields N I R U)) :
    ∃ f g, Linear h (R 0) P.obj (DirectSum.fields N I R U) f ∧ Linear h (R 0) (DirectSum.fields N I R U) P.obj g ∧
      h.compose f g=h.identity (P.obj 0) ∧ h.compose g f=h.identity (DirectSum.carrier N I U) :=
  absorb_of_shift N ring A B (shift_exists N inf).some inc proj split P

end
end Cotorsion.GBC.InternalModule.CoherentEnd
