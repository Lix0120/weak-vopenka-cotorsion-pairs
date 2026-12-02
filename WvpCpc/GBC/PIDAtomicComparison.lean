import WvpCpc.GBC.PIDAtomicLaws

namespace Cotorsion.GBC.ForcingOrder
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {P : ForcingOrder h}
noncomputable section

private theorem atomic_imp (A B : P.AtomicEquality) {a b p : M} (mp : r p P.carrier) :
    A.eq a b p → B.eq a b p := by
  refine name_induction (h:=h) (F:=fun v => ∀ w p, r p P.carrier → A.eq v w p → B.eq v w p) ?_ ?_ a b p mp
  · apply allClass (h:=h)
    apply h.all_mem_class (h.classMap_const P.carrier)
    let x := h.classMap_first.comp h h.classMap_first
    let y := h.classMap_first.comp h h.classMap_second
    exact h.implication_class (A.definable x y h.classMap_second) (B.definable x y h.classMap_second)
  · intro v ih w p mp ep
    obtain ⟨ab,ba⟩ := (A.unfold_eq _ _ _ mp).1 ep
    apply (B.unfold_eq _ _ _ mp).2
    constructor
    · intro x q z m mq mz zp zq
      obtain ⟨t,mt,tz,y,s,e,ms,ts,xy⟩ := ab x q z m mq mz zp zq
      exact ⟨t,mt,tz,y,s,e,ms,ts,ih x q m y t mt xy⟩
    · intro y s z m ms mz zp zs
      obtain ⟨t,mt,tz,x,q,e,mq,tq,xy⟩ := ba y s z m ms mz zp zs
      exact ⟨t,mt,tz,x,q,e,mq,tq,ih x q e y t mt xy⟩

theorem AtomicEquality.unique (A B : P.AtomicEquality) {a b p : M} (mp : r p P.carrier) :
    A.eq a b p ↔ B.eq a b p := ⟨atomic_imp A B mp,atomic_imp B A mp⟩

theorem CheckNames.forcesEq (C D : P.CheckNames) (x p : M) (mp : r p P.carrier) :
    P.ForcesEq (C.name x) (D.name x) p := by
  let good := {v | ∀ p, r p P.carrier → P.ForcesEq (C.name v) (D.name v) p}
  have cl : good ∈ classes := h.all_mem_class (h.classMap_const P.carrier) (P.atomicEquality.definable
    (h.classMap_first.comp h C.definable) (h.classMap_first.comp h D.definable) h.classMap_second)
  have all (x : M) : x ∈ good := by
    by_contra absent
    obtain ⟨y,bad,ind⟩ := h.class_foundation (h.class_neg cl) ⟨x,absent⟩
    apply bad
    intro s ms
    apply (P.atomicEquality.unfold_eq _ _ _ ms).2
    constructor
    · intro a q z m mq mz _ zq
      obtain ⟨⟨i,mi,rfl⟩,_⟩ := (C.entries _ _ _).1 m
      have gi : i ∈ good := Classical.byContradiction (ind _ mi)
      exact ⟨z,mz,P.refl _ mz,_,q,(D.entries _ _ _).2 ⟨⟨i,mi,rfl⟩,mq⟩,mq,zq,gi z mz⟩
    · intro a q z m mq mz _ zq
      obtain ⟨⟨i,mi,rfl⟩,_⟩ := (D.entries _ _ _).1 m
      have gi : i ∈ good := Classical.byContradiction (ind _ mi)
      exact ⟨z,mz,P.refl _ mz,_,q,(C.entries _ _ _).2 ⟨⟨i,mi,rfl⟩,mq⟩,mq,zq,gi z mz⟩
  exact all x p mp

def equalityClass (P : ForcingOrder h) : classes :=
  ⟨{i | P.ForcesEq (h.first (h.first i)) (h.second (h.first i)) (h.second i)},
    P.atomicEquality.definable (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second⟩

theorem mem_equalityClass {a b p : M} : h.opair (h.opair a b) p ∈ P.equalityClass.1 ↔ P.ForcesEq a b p := by
  simp only [equalityClass,Set.mem_setOf_eq,h.first_pair,h.second_pair]

def CheckNames.checkClass (C : P.CheckNames) : classes := ⟨h.classGraph C.name,C.definable⟩

theorem CheckNames.mem_checkClass (C : P.CheckNames) {x y : M} : h.opair x y ∈ C.checkClass.1 ↔ y=C.name x :=
  (h.rel_iff _).symm.trans h.rel_classGraph

end
end Cotorsion.GBC.ForcingOrder
