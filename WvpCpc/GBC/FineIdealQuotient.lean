import WvpCpc.GBC.ForcingBelow
import WvpCpc.GBC.ColimitRepresentatives

namespace Cotorsion.GBC
open Wilson InternalModule.DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A proper ideal J on the material power set of V. -/
structure SetIdeal (h : Model r classes) (V J : M) : Prop where
  typed : SubsetOf r J (h.powerSet V)
  empty : r h.emptySet J
  lower : ∀ {A B}, r B J → SubsetOf r A B → r A J
  union : ∀ {A B}, r A J → r B J → r (h.unionPair A B) J
  proper : ¬r V J

namespace SetIdeal
variable {V J : M} (I : SetIdeal h V J)

def LeMod (h : Model r classes) (J A B : M) := r (h.diffSet A B) J

theorem leMod_class {A B : M → M} (cA : h.ClassMap A) (cB : h.ClassMap B) :
    {p | LeMod h J (A p) (B p)} ∈ classes := (h.classMap_diffSet cA cB).membership h (h.classMap_const J)

include I in
theorem leMod_of_subset {A B : M} (sub : SubsetOf r A B) : LeMod h J A B :=
  I.lower I.empty (fun x m => ((h.mem_diffSet.1 m).2 (sub x (h.mem_diffSet.1 m).1)).elim)

include I in
theorem leMod_trans {A B C : M} (ab : LeMod h J A B) (bc : LeMod h J B C) : LeMod h J A C := by
  apply I.lower (I.union ab bc)
  intro x m
  obtain ⟨ma,nc⟩ := h.mem_diffSet.1 m
  by_cases mb : r x B
  · exact h.mem_unionPair.2 (Or.inr (h.mem_diffSet.2 ⟨mb,nc⟩))
  · exact h.mem_unionPair.2 (Or.inl (h.mem_diffSet.2 ⟨ma,mb⟩))

private theorem equiv_class (J : M) :
    {p | LeMod h J (h.first p) (h.second p) ∧ LeMod h J (h.second p) (h.first p)} ∈ classes :=
  h.class_conj (leMod_class h.classMap_first h.classMap_second) (leMod_class h.classMap_second h.classMap_first)

def equivRel (h : Model r classes) (V J : M) :=
  (h.separation _ (equiv_class (h:=h) J) (h.product (h.powerSet V) (h.powerSet V))).choose

theorem mem_equivRel {A B : M} (a : r A (h.powerSet V)) (b : r B (h.powerSet V)) :
    r (h.opair A B) (equivRel h V J) ↔ LeMod h J A B ∧ LeMod h J B A := by
  rw [equivRel,(h.separation _ (equiv_class (h:=h) J) _).choose_spec]
  simp only [h.pair_mem_product,a,b,and_self,true_and,Set.mem_setOf_eq,h.first_pair,h.second_pair]

include I in
theorem setoid : h.SetoidOn (h.powerSet V) (equivRel h V J) where
  refl _ a := (mem_equivRel a a).2 ⟨I.leMod_of_subset (fun _ m => m),I.leMod_of_subset (fun _ m => m)⟩
  symm _ a _ b ab := (mem_equivRel b a).2 ((mem_equivRel a b).1 ab).symm
  trans _ a _ b _ c ab bc := (mem_equivRel a c).2
    ⟨I.leMod_trans ((mem_equivRel a b).1 ab).1 ((mem_equivRel b c).1 bc).1,
      I.leMod_trans ((mem_equivRel b c).1 bc).2 ((mem_equivRel a b).1 ab).2⟩

def classOf (h : Model r classes) (V J A : M) := h.relationClass (h.powerSet V) (equivRel h V J) A

def quotient (h : Model r classes) (V J : M) := h.quotient (h.powerSet V) (equivRel h V J)

def positive (h : Model r classes) (V J : M) :=
  h.diffSet (quotient h V J) (h.upair (classOf h V J h.emptySet) (classOf h V J h.emptySet))

include I in
theorem mk_eq {A B : M} (a : r A (h.powerSet V)) (b : r B (h.powerSet V)) :
    classOf h V J A = classOf h V J B ↔ LeMod h J A B ∧ LeMod h J B A :=
  (h.relationClass_eq I.setoid a b).trans (mem_equivRel a b)

private theorem empty_mem_pow : r h.emptySet (h.powerSet V) := (h.mem_powerSet _ _).2 fun x m => (h.not_mem_empty x m).elim

include I in
theorem mk_eq_zero {A : M} (a : r A (h.powerSet V)) : classOf h V J A = classOf h V J h.emptySet ↔ r A J := by
  rw [I.mk_eq a empty_mem_pow]
  constructor
  · intro m
    exact I.lower m.1 (fun x mx => h.mem_diffSet.2 ⟨mx,h.not_mem_empty x⟩)
  · intro m
    exact ⟨I.lower m (fun _ mx => (h.mem_diffSet.1 mx).1),I.leMod_of_subset (fun x mx => (h.not_mem_empty x mx).elim)⟩

include I in
theorem mk_positive {A : M} (a : r A (h.powerSet V)) : r (classOf h V J A) (positive h V J) ↔ ¬r A J := by
  change r _ (h.diffSet _ _) ↔ _
  rw [h.mem_diffSet,h.mem_upair,or_self,I.mk_eq_zero a]
  exact and_iff_right (h.mem_quotient.2 ⟨A,a,rfl⟩)

include I in
theorem positive_rep {p : M} (mp : r p (positive h V J)) :
    r (chosenMember h p) (h.powerSet V) ∧ classOf h V J (chosenMember h p)=p ∧ ¬r (chosenMember h p) J := by
  obtain ⟨A,a,rfl⟩ := h.mem_quotient.1 (h.mem_diffSet.1 mp).1
  have mr := chosenMember_mem (h:=h) (A:=classOf h V J A) ⟨A,h.mem_relationClass.2 ⟨a,I.setoid.refl _ a⟩⟩
  obtain ⟨b,e⟩ := h.mem_relationClass.1 mr
  have eq : classOf h V J (chosenMember h (classOf h V J A)) = classOf h V J A := ((h.relationClass_eq I.setoid a b).2 e).symm
  exact ⟨b,eq,(I.mk_positive b).1 (by rw [eq]; exact mp)⟩

private theorem order_class (J : M) :
    {p | LeMod h J (chosenMember h (h.first p)) (chosenMember h (h.second p))} ∈ classes :=
  leMod_class (h.classMap_first.comp h chosenMember_class) (h.classMap_second.comp h chosenMember_class)

def order (h : Model r classes) (V J : M) :=
  (h.separation _ (order_class (h:=h) J) (h.product (positive h V J) (positive h V J))).choose

theorem mem_order {p q : M} (mp : r p (positive h V J)) (mq : r q (positive h V J)) :
    r (h.opair p q) (order h V J) ↔ LeMod h J (chosenMember h p) (chosenMember h q) := by
  rw [order,(h.separation _ (order_class (h:=h) J) _).choose_spec]
  simp only [h.pair_mem_product,mp,mq,and_self,true_and,Set.mem_setOf_eq,h.first_pair,h.second_pair]

def forcing (I : SetIdeal h V J) : ForcingOrder h where
  carrier := positive h V J
  order := order h V J
  typed := fun _ m => ((h.separation _ (order_class (h:=h) J) _).choose_spec _ |>.1 m).1
  nonempty := ⟨classOf h V J V,(I.mk_positive ((h.mem_powerSet _ _).2 (fun _ m => m))).2 I.proper⟩
  refl _ m := (mem_order m m).2 (I.leMod_of_subset (fun _ e => e))
  trans _ m _ t _ s a b := (mem_order m s).2 (I.leMod_trans ((mem_order m t).1 a) ((mem_order t s).1 b))
  antisymm := by
    intro p mp q mq pq qp
    obtain ⟨a,ea,_⟩ := I.positive_rep mp
    obtain ⟨b,eb,_⟩ := I.positive_rep mq
    exact ea.symm.trans (((I.mk_eq a b).2 ⟨(mem_order mp mq).1 pq,(mem_order mq mp).1 qp⟩).trans eb)

def BelowSet (h : Model r classes) (J p A : M) := LeMod h J (chosenMember h p) A

theorem belowSet_class {p A : M → M} (cp : h.ClassMap p) (cA : h.ClassMap A) :
    {v | BelowSet h J (p v) (A v)} ∈ classes := leMod_class (cp.comp h chosenMember_class) cA

theorem belowSet_mono {p q A : M} (mp : r p I.forcing.carrier) (mq : r q I.forcing.carrier)
    (qp : I.forcing.Le q p) (b : BelowSet h J p A) : BelowSet h J q A := I.leMod_trans ((mem_order mq mp).1 qp) b

theorem belowSet_inter {p A B : M} (mp : r p I.forcing.carrier) (a : BelowSet h J p A) (b : BelowSet h J p B) :
    ∃ x, r x A ∧ r x B := by
  by_contra! none
  apply (I.positive_rep mp).2.2 (I.lower (I.union a b) ?_)
  intro x mx
  by_cases ma : r x A
  · exact h.mem_unionPair.2 (Or.inr (h.mem_diffSet.2 ⟨mx,none x ma⟩))
  · exact h.mem_unionPair.2 (Or.inl (h.mem_diffSet.2 ⟨mx,ma⟩))

end SetIdeal
end
end Cotorsion.GBC
