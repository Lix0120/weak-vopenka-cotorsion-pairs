import WvpCpc.GBC.WilsonTerms
import WvpCpc.GBC.WilsonAssignment

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace FilterOn
variable {I F : M} (u : FilterOn h I F)

def Large (r : M → M → Prop) (F : M) (P : M → Prop) : Prop := ∃ A, r A F ∧ ∀ x, r x A → P x

include u
theorem large_of_forall {P : M → Prop} (a : ∀ x, r x I → P x) : Large r F P := ⟨I,u.univ,a⟩
theorem large_mono {P Q : M → Prop} (p : Large r F P) (d : ∀ x, r x I → P x → Q x) : Large r F Q := by
  obtain ⟨A,au,ap⟩ := p
  exact ⟨A,au,fun x hx => d x (u.sets _ au x hx) (ap x hx)⟩
theorem large_and {P Q : M → Prop} (p : Large r F P) (q : Large r F Q) : Large r F (fun x => P x ∧ Q x) := by
  obtain ⟨A,au,ap⟩ := p
  obtain ⟨B,bu,bq⟩ := q
  exact ⟨_,u.inter _ au _ bu,fun x hx => ⟨ap x (h.mem_interSet.1 hx).1,bq x (h.mem_interSet.1 hx).2⟩⟩
theorem exists_large {P : M → Prop} (p : Large r F P) : ∃ x, r x I ∧ P x := by
  obtain ⟨A,au,ap⟩ := p
  obtain ⟨x,hx⟩ := u.nonempty au
  exact ⟨x,u.sets _ au x hx,ap x hx⟩
theorem large_iff {P : M → Prop} {A : M} (e : ∀ x, r x A ↔ r x I ∧ P x) : Large r F P ↔ r A F := by
  constructor
  · rintro ⟨B,bu,p⟩
    exact u.mono _ bu _ (fun x hx => (e x).2 ⟨u.sets _ bu x hx,p x hx⟩) (fun x hx => ((e x).1 hx).1)
  · exact fun a => ⟨A,a,fun x hx => ((e x).1 hx).2⟩
end FilterOn
open FilterOn

theorem UltraOn.large_imp {I F : M} (u : UltraOn h I F) {P Q : M → Prop} (cp : {a | P a} ∈ classes) :
    Large r F (fun x => P x → Q x) ↔ (Large r F P → Large r F Q) := by
  refine ⟨fun l p => u.large_mono (u.large_and l p) (fun _ _ e => e.1 e.2),?_⟩
  intro imp
  obtain ⟨A,ma⟩ := h.separation _ cp I
  rcases u.decide A (fun x hx => ((ma x).1 hx).1) with pos | neg
  · exact u.large_mono (imp ((u.large_iff ma).2 pos)) (fun _ _ e _ => e)
  · exact ⟨_,neg,fun x hx p => ((h.mem_diffSet.1 hx).2 ((ma x).2 ⟨(h.mem_diffSet.1 hx).1,p⟩)).elim⟩

namespace Term
variable (h)
noncomputable section

private def tests (E : Set M) : Set M := {p | h.opair
    (h.value (h.first (h.first p)) (h.second p)) (h.value (h.second (h.first p)) (h.second p)) ∈ E}

private theorem tests_class {E : Set M} (c : E ∈ classes) : tests h E ∈ classes :=
  (((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second).pair h
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)).preimage h c

private def observation {E : Set M} (c : E ∈ classes) (I p : M) := h.classSection (tests_class h c) p I
private theorem mem_obs {E : Set M} (c : E ∈ classes) {I s t a : M} : r a (observation h c I (h.opair s t)) ↔
    r a I ∧ h.opair (h.value s a) (h.value t a) ∈ E := by simp [observation,h.mem_classSection,tests]

private def relation {E : Set M} (c : E ∈ classes) (I F T : M) : M :=
  h.classSection ((h.classMap_classSection (tests_class h c) h.classMap_second (h.classMap_const I)).membership h (h.classMap_const F)) I (h.product T T)

private theorem mem_relation {E : Set M} (c : E ∈ classes) {I F T s t : M} (u : FilterOn h I F) :
    r (h.opair s t) (relation h c I F T) ↔ r s T ∧ r t T ∧ Large r F (fun a => h.opair (h.value s a) (h.value t a) ∈ E) := by
  rw [relation,h.mem_classSection,h.pair_mem_product]
  change (r s T ∧ r t T) ∧ r (observation h c I (h.second (h.opair I (h.opair s t)))) F ↔ _
  rw [h.second_pair,← u.large_iff (fun a => mem_obs h c (a:=a))]
  tauto

private def eqClass : Set M := {p | h.first p = h.second p}
private def memClass : Set M := {p | r (h.first p) (h.second p)}
private theorem eqClass_class : eqClass h ∈ classes := h.classMap_first.equalizer h h.classMap_second
private theorem memClass_class : memClass h ∈ classes := h.classMap_first.membership h h.classMap_second

def termEq (I F T : M) := relation h (eqClass_class h) I F T

theorem mem_termEq {I F T s t : M} (u : FilterOn h I F) : r (h.opair s t) (termEq h I F T) ↔
    r s T ∧ r t T ∧ Large r F (fun a => h.value s a = h.value t a) := by
  simpa [termEq,eqClass] using mem_relation h (eqClass_class h) (T:=T) (s:=s) (t:=t) u

variable {h}
theorem eq_setoid {I F T : M} (u : FilterOn h I F) : h.SetoidOn T (termEq h I F T) := by
  refine ⟨fun s hs => (mem_termEq _ u).2 ⟨hs,hs,u.large_of_forall (fun _ _ => rfl)⟩,?_,?_⟩
  · intro s hs t ht st
    exact (mem_termEq _ u).2 ⟨ht,hs,u.large_mono ((mem_termEq _ u).1 st).2.2 (fun _ _ e => e.symm)⟩
  · intro s hs t _ v hv st tv
    exact (mem_termEq _ u).2 ⟨hs,hv,u.large_mono (u.large_and ((mem_termEq _ u).1 st).2.2 ((mem_termEq _ u).1 tv).2.2) (fun _ _ e => e.1.trans e.2)⟩

variable (h)
def quotient (I F T : M) := h.quotient T (termEq h I F T)
def termClass (I F T t : M) := h.relationClass T (termEq h I F T) t

theorem mem_quotient {I F T x : M} : r x (quotient h I F T) ↔ ∃ t, r t T ∧ x = termClass h I F T t := h.mem_quotient

theorem class_eq {I F T s t : M} (u : FilterOn h I F) (hs : r s T) (ht : r t T) : termClass h I F T s = termClass h I F T t ↔
    Large r F (fun a => h.value s a = h.value t a) := by
  rw [termClass,termClass,h.relationClass_eq (eq_setoid u) hs ht,mem_termEq h u]
  simp [hs,ht]

private def pairClasses (I F T z : M) := h.opair (termClass h I F T (h.first z)) (termClass h I F T (h.second z))
private theorem pairClasses_class (I F T : M) : h.ClassMap (pairClasses h I F T) :=
  (h.classMap_relationClass (h.classMap_const _) (h.classMap_const _) h.classMap_first).pair h
   (h.classMap_relationClass (h.classMap_const _) (h.classMap_const _) h.classMap_second)

def quotientRelation (I F T : M) := h.classImage (pairClasses_class h I F T) (relation h (memClass_class h) I F T)

theorem class_mem {I F T s t : M} (u : FilterOn h I F) (hs : r s T) (ht : r t T) :
    r (h.opair (termClass h I F T s) (termClass h I F T t)) (quotientRelation h I F T) ↔
      Large r F (fun a => r (h.value s a) (h.value t a)) := by
  rw [quotientRelation,h.mem_classImage]
  have test (x y : M) := mem_relation h (memClass_class h) (T:=T) (s:=x) (t:=y) u
  simp only [memClass,Set.mem_setOf_eq,h.first_pair,h.second_pair] at test
  constructor
  · rintro ⟨p,hp,eqn⟩
    have dom := (h.mem_classSection _).1 (show r p (relation h (memClass_class h) I F T) from hp)
    obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 dom.1
    have rel := ((test x y).1 hp).2.2
    have e := h.opair_inj eqn
    simp only [h.first_pair,h.second_pair] at e
    have se := (class_eq h u hx hs).1 e.1
    have te := (class_eq h u hy ht).1 e.2
    exact u.large_mono (u.large_and (u.large_and se te) rel) (fun _ _ b => b.1.1 ▸ b.1.2 ▸ b.2)
  · exact fun l => ⟨h.opair s t,(test _ _).2 ⟨hs,ht,l⟩,by simp [pairClasses]⟩

end
end Term
end Cotorsion.GBC.Wilson
