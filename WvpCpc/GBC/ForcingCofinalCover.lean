import WvpCpc.GBC.ForcingBelow

namespace Cotorsion.GBC.ForcingOrder
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable (P : ForcingOrder h) {D : M} (U : M → M → M → Prop)

private def Avoid (n p x : M) : Prop := ∀ q, r q P.carrier → P.Le q p →
  ∀ y, r y D → SubsetOf r x y → ¬U n q y

variable (cls : ∀ {n p x : M → M}, h.ClassMap n → h.ClassMap p → h.ClassMap x →
  {u | U (n u) (p u) (x u)} ∈ classes)
include cls in
private theorem avoid_class {n p x : M → M} (cn : h.ClassMap n) (cp : h.ClassMap p) (cx : h.ClassMap x) :
    {u | Avoid P (D:=D) U (n u) (p u) (x u)} ∈ classes := by
  apply h.all_mem_class (h.classMap_const P.carrier)
  apply h.implication_class ((h.classMap_second.pair h (h.classMap_first.comp h cp)).membership h (h.classMap_const P.order))
  apply h.all_mem_class (h.classMap_const D)
  let base := h.classMap_first.comp h h.classMap_first
  exact h.implication_class (h.subset_class (base.comp h cx) h.classMap_second)
    (h.class_neg (cls (base.comp h cn) (h.classMap_first.comp h h.classMap_second) h.classMap_second))

/-- A countable cover of D has a cofinal member below a condition. -/
theorem cofinal_cover (N : NaturalNumbers h) {κ D : M} (cc : P.SquareCC κ) (hω : CardLE h N.set κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (U : M → M → M → Prop)
    (cls : ∀ {n p x : M → M}, h.ClassMap n → h.ClassMap p → h.ClassMap x →
      {u | U (n u) (p u) (x u)} ∈ classes)
    (mono : ∀ {n p q x}, r p P.carrier → r q P.carrier → P.Le q p → U n p x → U n q x)
    (cover : ∀ p, r p P.carrier → ∀ x, r x D → ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ n, r n N.set ∧ U n q x) :
    ∃ n, r n N.set ∧ ∃ p, r p P.carrier ∧ ∀ q, r q P.carrier → P.Le q p → ∀ x, r x D →
      ∃ t, r t P.carrier ∧ P.Le t q ∧ ∃ y, r y D ∧ SubsetOf r x y ∧ U n t y := by
  classical
  by_contra! neg
  let Bad (n q x : M) := r x D ∧ Avoid P (D:=D) U n q x
  have dense (n : M) (mn : r n N.set) (p : M) (mp : r p P.carrier) :
      ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ x, Bad n q x := by
    obtain ⟨q,mq,qp,x,mx,nx⟩ := neg n mn p mp
    exact ⟨q,mq,qp,x,mx,nx⟩
  let F (n z : M) := r z D ∧ ∀ p, r p P.carrier →
    ∃ q, r q P.carrier ∧ P.Le q p ∧ Avoid P (D:=D) U n q z
  have bound (n : M) (mn : r n N.set) : ∃ z, F n z := by
    let C := {a | Bad n (h.first a) (h.second a)}
    have cC : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
      (avoid_class P U cls (h.classMap_const n) h.classMap_first h.classMap_second)
    obtain ⟨W,mem⟩ := h.separation _ (h.exists_class (P:=Bad n) cC) P.carrier
    have mw (q : M) : r q W ↔ r q P.carrier ∧ ∃ x, Bad n q x := mem q
    obtain ⟨A,sub,ant,pred⟩ := Antichain.maximal (h:=h) P.Compatible (fun a b => P.compatible_class a b)
      W (fun q mq => P.compatible_refl ((mw q).1 mq).1) (fun {_ _} c => P.compatible_symm c)
    obtain ⟨x,cx,pick⟩ := h.choiceMap cC
    have rel (q z : M) : Rel r C q z ↔ Bad n q z := by simp [C,h.rel_iff]
    have chosen {q : M} (mq : r q A) : Bad n q (x q) := by
      obtain ⟨z,hz⟩ := ((mw q).1 (sub q mq)).2
      exact (rel q _).1 (pick q ⟨z,(rel q z).2 hz⟩)
    have card := (CardLE.image_le (X:=A) cx).trans (P.cc_of_square cc (fun q mq => ((mw q).1 (sub q mq)).1) ant)
    obtain ⟨z,mz,ub⟩ := upper (h.classImage cx A) (fun a ma => by
      obtain ⟨q,mq,rfl⟩ := (h.mem_classImage cx _ _).1 ma
      exact (chosen mq).1) card
    refine ⟨z,mz,?_⟩
    intro p mp
    obtain ⟨q,mq,qp,d,hd⟩ := dense n mn p mp
    obtain ⟨b,mb,t,mt,tq,tb⟩ := pred q ((mw q).2 ⟨mq,d,hd⟩)
    have bp := ((mw b).1 (sub b mb)).1
    refine ⟨t,mt,P.trans t mt q mq p mp tq qp,?_⟩
    intro u mu ut y my zy
    apply (chosen mb).2 u mu (P.trans u mu t mt b bp ut tb) y my
    exact fun v mv => zy v (ub (x b) ((h.mem_classImage cx _ _).2 ⟨b,mb,rfl⟩) v mv)
  let K := {a | F (h.first a) (h.second a)}
  have ck : K ∈ classes := by
    apply h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    apply h.all_mem_class (h.classMap_const P.carrier)
    apply h.exists_class
    let pair := h.classMap_first.comp h h.classMap_first
    let p := h.classMap_first.comp h h.classMap_second
    exact h.class_conj (h.classMap_second.membership h (h.classMap_const P.carrier)) (h.class_conj
      ((h.classMap_second.pair h p).membership h (h.classMap_const P.order))
      (avoid_class P U cls (pair.comp h h.classMap_first) h.classMap_second (pair.comp h h.classMap_second)))
  obtain ⟨b,cb,pick⟩ := h.choiceMap ck
  have rel (n z : M) : Rel r K n z ↔ F n z := by simp [K,h.rel_iff]
  have chosen {n : M} (mn : r n N.set) : F n (b n) := by
    obtain ⟨z,mz⟩ := bound n mn
    exact (rel n _).1 (pick n ⟨z,(rel n z).2 mz⟩)
  obtain ⟨z,mz,ub⟩ := upper (h.classImage cb N.set) (fun a ma => by
    obtain ⟨n,mn,rfl⟩ := (h.mem_classImage cb _ _).1 ma
    exact (chosen mn).1) ((CardLE.image_le cb).trans hω)
  obtain ⟨p,mp⟩ := P.nonempty
  obtain ⟨q,mq,_,n,mn,hit⟩ := cover p mp z mz
  obtain ⟨t,mt,tq,avoid⟩ := (chosen mn).2 q mq
  exact avoid t mt (P.refl t mt) z mz (ub (b n) ((h.mem_classImage cb _ _).2 ⟨n,mn,rfl⟩)) (mono mq mt tq hit)

end
end Cotorsion.GBC.ForcingOrder
