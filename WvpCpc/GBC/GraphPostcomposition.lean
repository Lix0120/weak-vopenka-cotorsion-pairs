import WvpCpc.GBC.GraphGroupHom

namespace Cotorsion.GBC.BoundedGraph
open Wilson InternalModule InternalPadic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {X Y k : M}
noncomputable section

theorem cancel_injective_graph {U X Y f g k : M} (f₀ : IsGraphHom r U X f) (g₀ : IsGraphHom r U X g)
    (ki : Injection h (h.first X) (h.first Y) k) (eq : h.compose f k=h.compose g k) : f=g := by
  have F := (f₀.values (h:=h)).1
  have G := (g₀.values (h:=h)).1
  apply h.function_ext F G
  intro x hx
  exact ki.inj _ (h.value_mem F hx) _ (h.value_mem G hx) ((h.compose_value F hx).symm.trans ((congrArg (h.value · x) eq).trans (h.compose_value G hx)))

theorem cancel_post {I l s t X Y k : M} (hs : r s (arrows h I)) (ht : r t (arrows h I))
    (sl : target h s=X) (tl : target h t=X) (ki : Injection h (h.first X) (h.first Y) k)
    (lk : l=tag h X Y k) (eq : comp h s l=comp h t l) : s=t := by
  subst l
  obtain ⟨U,_,V,_,f,ff,rfl⟩ := (mem_arrows h).1 hs
  obtain ⟨W,_,Z,_,g,fg,rfl⟩ := (mem_arrows h).1 ht
  simp only [target_tag] at sl tl
  subst V; subst Z
  have e₁ := congrArg (source h) eq
  simp only [comp,source_tag] at e₁
  subst W
  have e₂ := congrArg (arrow h) eq
  simp only [comp,arrow_tag] at e₂
  rw [cancel_injective_graph ff fg ki e₂]

theorem post_retraction (N : NaturalNumbers h) (hx : r X (objects h N.set)) (hy : r Y (objects h N.set))
    (hk : IsGraphHom r X Y k) (ki : Injection h (h.first X) (h.first Y) k) :
    let d := generator (Coefficients.integer N) N.set (tag h X Y k) ((tag_mem h).2 ⟨hx,hy,hk⟩)
    ∃ L : FreeModule.Map (Coefficients.integer N) (Basis.basis h N.set) (Basis.basis h N.set),
      FreeModule.Coded (Coefficients.integer N) L ∧ ∀ x, L ((graphAlgebra N).B.op d x)=(graphAlgebra N).B.op (Corner.idem (Coefficients.integer N) hx) x := by
  classical
  let Z := Coefficients.integer N
  let S := monoidWithZero (h:=h) N.set
  let d := tag h X Y k
  have hd : r d (arrows h N.set) := (tag_mem h).2 ⟨hx,hy,hk⟩
  let a := generator Z N.set d hd
  let B := (graphAlgebra N).B
  let id := Corner.idem Z hx
  have ct : h.ClassMap (fun t=>target h t) := h.classMap_second.comp h h.classMap_first
  obtain ⟨U,mU⟩ := h.separation _ (ct.equalizer h (h.classMap_const X)) (arrows h N.set)
  have mem (t : M) : r t U ↔ r t (arrows h N.set) ∧ target h t=X := mU t
  let f (t : M) := Basis.ofArrow h (comp h t d)
  have cf : h.ClassMap f := by
    simpa only [Function.comp_def,id_eq,h.first_pair,h.second_pair,f] using (((h.classMap_id.pair h (h.classMap_const d)).comp h (comp_class h)).comp h (Basis.ofArrow_class h))
  obtain ⟨g,cg,inv⟩ := ModelOps.partial_inverse h cf U
  have back (t : M) (tU : r t U) : g (f t)=t := by
    obtain ⟨gu,e⟩ := inv _ ⟨t,tU,rfl⟩
    exact cancel_post (mem _ |>.1 gu).1 (mem t |>.1 tU).1 (mem _ |>.1 gu).2 (mem t |>.1 tU).2 ki rfl (h.opair_inj e).2
  let q (b : M) := if r (g b) U then GroupRepresentation.element (N:=N) (g b) else FreeModule.zero Z S.basis
  have cq : h.ClassMap q := Model.ClassMap.ite h (cg.membership h (h.classMap_const U)) (cg.comp h (GroupRepresentation.element_class (N:=N))) (h.classMap_const _)
  obtain ⟨_,Q,qf,qv,_⟩ := cq.onSet h S.basis
  have fn : IsFunction r S.basis (FreeModule.coefficients Z S.basis) Q := h.IsFunction_of_values qf (fun b hb => by
    rw [qv b hb]
    unfold q
    split
    · rename_i gm
      exact (generator Z N.set (g b) ((mem _).1 gm).1).2
    · exact (0 : GroupRepresentation.A (N:=N)).2)
  let F := FreeModule.lift Z S.basis (FreeModule.fields Z S.basis) Q
  have LF := (FreeModule.lift_spec Z (FreeModule.module Z S.basis) fn).1
  let L := FreeModule.mapOfCode Z LF
  have cL := FreeModule.coded_mapOfCode Z LF
  have recover (s : M) (su : r s U) (sd : target h s=source h d) :
      L (generator Z N.set (comp h s d) (comp_mem h ((mem s).1 su).1 hd sd))=generator Z N.set s ((mem s).1 su).1 := by
    have cmp := comp_mem h ((mem s).1 su).1 hd sd
    let b : FreeModule.Point (r:=r) S.basis := ⟨f s,(Basis.mem_basis h).2 (Or.inr ⟨_,cmp,rfl⟩)⟩
    have bv : generator Z N.set (comp h s d) cmp=FreeModule.basisVector Z b := Subtype.ext (if_neg (Basis.ofArrow_ne_zero h _))
    rw [bv]
    apply Subtype.ext
    have e := ((FreeModule.lift_spec Z (FreeModule.module Z S.basis) fn).2 b.1 b.2).trans (qv b.1 b.2)
    change _=q (f s) at e
    simpa only [q,back s su,if_pos su] using e
  refine ⟨L,cL,fun x=>?_⟩
  apply LinearMap.congr_fun ((cL.comp Z (B.right a)).ext Z (B.right id) ?_) x
  intro q'
  rcases (Basis.mem_basis h).1 q'.2 with u|⟨s,hs,qs⟩
  · have eu : FreeModule.basisVector Z q'=algebraUnit N := by
      have ev := ContractedMonoidRing.vector_basis Z S q' ((S.nonzero _).1 q'.2).1
      exact ev.symm.trans (Subtype.ext (congrArg (ContractedMonoidRing.elem Z S) u))
    change L (B.op a _) = B.op id _
    rw [eu,show B.op a (algebraUnit N)=a from (graphAlgebra N).mul_one a,show B.op id (algebraUnit N)=id from (graphAlgebra N).mul_one id]
    have memi := (mem _).2 ⟨identity_mem h hx,by simp [identity]⟩
    have idd : comp h (identity h X) d=d := by simpa only [d,source_tag] using id_comp h hd
    have e := recover _ memi (by simp [identity,d])
    simpa only [idd] using e
  · have eb : FreeModule.basisVector Z q'=generator Z N.set s hs := by
      have ev := ContractedMonoidRing.vector_basis Z S q' ((S.nonzero _).1 q'.2).1
      exact ev.symm.trans (Subtype.ext (congrArg (ContractedMonoidRing.elem Z S) qs.symm))
    change L (B.op a _) = B.op id _
    rw [eb,show B.op id (generator Z N.set s hs)=_ from Corner.idem_generator Z hx hs]
    by_cases ok : target h s=X
    · have sd : target h s=source h d := by simpa [d] using ok
      rw [if_pos ok,show B.op a (generator Z N.set s hs)=_ from generator_mul Z N.set hs hd sd]
      exact recover _ ((mem _).2 ⟨hs,ok⟩) sd
    · have sd : target h s≠source h d := by simpa [d] using ok
      rw [if_neg ok,show B.op a (generator Z N.set s hs)=0 from generator_mul_zero Z N.set hs hd sd,map_zero]

end
end Cotorsion.GBC.BoundedGraph
