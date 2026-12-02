import WvpCpc.GBC.PIDAtomic

namespace Cotorsion.GBC.ForcingOrder
open Wilson InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

structure CheckNames where
  name : M → M
  definable : h.ClassMap name
  entries : ∀ x a p, r (h.opair a p) (name x) ↔ (∃ y, r y x ∧ name y=a) ∧ r p P.carrier

private def prior (V : RankData h) (z : M) := h.value (h.value (h.first z) (V.rank (h.second z))) (h.second z)
private theorem prior_class (V : RankData h) : h.ClassMap (prior V) :=
  (h.classMap_first.apply h (h.classMap_second.comp h V.rank_class)).apply h h.classMap_second

private def nextName (V : RankData h) (z : M) :=
  h.product (h.range (h.table (prior V) (prior_class V) (h.first z) (h.second z))) P.carrier

private theorem next_class (V : RankData h) : h.ClassMap (nextName P V) :=
  h.classMap_product ((Model.ClassMap.table_params h (prior_class V) h.classMap_first h.classMap_second).comp h h.classMap_range) (h.classMap_const _)

private def checkStep (V : RankData h) (hist : M) :=
  h.table (nextName P V) (next_class P V) hist (V.level (h.successor (h.domain hist)))

private theorem checkStep_class (V : RankData h) : h.ClassMap (checkStep P V) :=
  Model.ClassMap.table h (next_class P V) ((h.classMap_domain.comp h h.classMap_successor).comp h V.level_class)

theorem checkNames_exists : Nonempty P.CheckNames := by
  obtain ⟨V⟩ := rankData_exists h
  obtain ⟨F,cF,rec⟩ := ModelOps.ordinal_recursion h (checkStep_class P V)
  let chk (x : M) := h.value (F (V.rank x)) x
  refine ⟨⟨chk,(V.rank_class.comp h cF).apply h h.classMap_id,?_⟩⟩
  intro x a p
  obtain ⟨H,B,fH,val,step⟩ := rec (V.rank x) (V.ordinal x)
  have mx : r x (V.level (h.successor (h.domain H))) := by
    rw [h.domain_of_function fH]
    exact (V.mem_level (h.successor_ordinal (V.ordinal x))).2 ((h.mem_successor _ _).2 (Or.inl rfl))
  have out : chk x = h.product (h.range (h.table (prior V) (prior_class V) H x)) P.carrier := by
    simp only [chk,step,checkStep,h.table_val _ _ _ _ mx,nextName,h.first_pair,h.second_pair]
  obtain ⟨B,funH,ev⟩ := h.table_function (prior_class V) H x
  rw [out,h.pair_mem_product,word_range funH]
  apply and_congr_left
  intro _
  exact exists_congr fun y => and_congr_right fun m => by simp only [ev y m,prior,h.first_pair,h.second_pair,val _ (V.rank_mem m),chk]

def checkNames : P.CheckNames := P.checkNames_exists.some

/-- The forcing relation for membership between two names in the model. -/
def ForcesMem (a b p : M) := ∀ q, r q P.carrier → P.Le q p →
  ∃ t, r t P.carrier ∧ P.Le t q ∧ ∃ y s, r (h.opair y s) b ∧ r s P.carrier ∧ P.Le t s ∧ P.atomicEquality.eq a y t

theorem forcesMem_class {a b p : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) (cp : h.ClassMap p) :
    {v | P.ForcesMem (a v) (b v) (p v)} ∈ classes := by
  let C := {v | P.atomicEquality.eq (h.first (h.first v)) (h.second (h.first v)) (h.second v)}
  have cC : C ∈ classes := P.atomicEquality.definable (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second
  let w := Expr.var (A:=ℕ)
  let le (i j : ℕ) : SetFormula 1 := .mem (.pair (w i) (w j)) (w 4)
  let hit : SetFormula 1 := .conj (le 6 8) (.pred 0 (.pair (.pair (w 0) (w 7)) (w 6)))
  let entry : SetFormula 1 := .ex 7 (.ex 8 (.conj (.mem (.pair (w 7) (w 8)) (w 1)) (.conj (.mem (w 8) (w 3)) hit)))
  let φ : SetFormula 1 := .allIn 5 (w 3) ((le 5 2).imp (.exIn 6 (w 3) (.conj (le 6 5) entry)))
  let args : Fin 5 → M → M := ![a,b,p,fun _ => P.carrier,fun _ => P.order]
  have cls := h.formula_class φ (K:=fun _ => C) (fun _ => cC) args (fun i => by fin_cases i <;> first | assumption | exact h.classMap_const _)
  simpa only [ForcesMem,φ,le,entry,hit,w,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,
    args,Set.mem_setOf_eq,C,h.first_pair,h.second_pair] using cls

private theorem forall_class {F : M → M → Prop} (cl : {i | F (h.first i) (h.second i)} ∈ classes) :
    {x | ∀ y, F x y} ∈ classes := by simpa only [Set.mem_setOf_eq,h.first_pair,h.second_pair] using h.all_pairs_class cl

private theorem ground_eq_class (C : P.CheckNames) : {x | ∀ y p, r p P.carrier →
    (P.atomicEquality.eq (C.name x) (C.name y) p ↔ x=y)} ∈ classes := by
  apply forall_class
  apply h.all_mem_class (h.classMap_const P.carrier)
  let x := h.classMap_first.comp h h.classMap_first
  let y := h.classMap_first.comp h h.classMap_second
  have eq₁ := P.atomicEquality.definable (x.comp h C.definable) (y.comp h C.definable) h.classMap_second
  have eq₂ := x.equalizer h y
  convert h.class_conj (h.implication_class eq₁ eq₂) (h.implication_class eq₂ eq₁) using 1
  ext t
  exact iff_iff_implies_and_implies

theorem forcesEq_check (C : P.CheckNames) {x y p : M} (mp : r p P.carrier) :
    P.atomicEquality.eq (C.name x) (C.name y) p ↔ x=y := by
  classical
  let Good (v : M) := ∀ y p, r p P.carrier → (P.atomicEquality.eq (C.name v) (C.name y) p ↔ v=y)
  have all (x : M) : Good x := by
    by_contra fail
    obtain ⟨v,bad,lower⟩ := h.class_foundation (h.class_neg (ground_eq_class P C)) ⟨x,fail⟩
    have ih (z : M) (mz : r z v) : Good z := not_not.mp (lower z mz)
    apply bad
    intro w p mp
    rw [P.atomicEquality.unfold_eq _ _ _ mp]
    constructor
    · rintro ⟨l,rgt⟩
      apply h.extensional
      intro z
      constructor
      · intro mz
        obtain ⟨t,mt,_,d,s,entry,_,_,eq⟩ := l _ p p ((C.entries _ _ _).2 ⟨⟨z,mz,rfl⟩,mp⟩) mp mp (P.refl _ mp) (P.refl _ mp)
        obtain ⟨⟨u,mu,rfl⟩,_⟩ := (C.entries _ _ _).1 entry
        exact ((ih z mz u t mt).1 eq) ▸ mu
      · intro mz
        obtain ⟨t,mt,_,d,s,entry,_,_,eq⟩ := rgt _ p p ((C.entries _ _ _).2 ⟨⟨z,mz,rfl⟩,mp⟩) mp mp (P.refl _ mp) (P.refl _ mp)
        obtain ⟨⟨u,mu,rfl⟩,_⟩ := (C.entries _ _ _).1 entry
        exact ((ih u mu z t mt).1 eq) ▸ mu
    · rintro rfl
      have both (x q z : M) (entry : r (h.opair x q) (C.name v)) (_ : r q P.carrier) (mz : r z P.carrier)
          (_ : P.Le z p) (_ : P.Le z q) : ∃ t, r t P.carrier ∧ P.Le t z ∧ ∃ y s,
          r (h.opair y s) (C.name v) ∧ r s P.carrier ∧ P.Le t s ∧ P.atomicEquality.eq x y t ∧ P.atomicEquality.eq y x t := by
        obtain ⟨⟨u,mu,rfl⟩,_⟩ := (C.entries _ _ _).1 entry
        have e := (ih u mu u z mz).2 rfl
        exact ⟨z,mz,P.refl _ mz,_,z,(C.entries _ _ _).2 ⟨⟨u,mu,rfl⟩,mz⟩,mz,P.refl _ mz,e,e⟩
      constructor <;> intro x q z m mq mz zp zq <;> obtain ⟨t,mt,tz,y,s,ms,sp,ts,eq,eq'⟩ := both x q z m mq mz zp zq
      · exact ⟨t,mt,tz,y,s,ms,sp,ts,eq⟩
      · exact ⟨t,mt,tz,y,s,ms,sp,ts,eq'⟩
  exact all x y p mp

theorem forcesMem_check (C : P.CheckNames) {x y p : M} (mp : r p P.carrier) :
    P.ForcesMem (C.name x) (C.name y) p ↔ r x y := by
  constructor
  · intro f
    obtain ⟨t,mt,_,b,s,mb,_,_,eq⟩ := f p mp (P.refl _ mp)
    obtain ⟨⟨u,mu,rfl⟩,_⟩ := (C.entries _ _ _).1 mb
    exact ((P.forcesEq_check C mt).1 eq) ▸ mu
  · intro m q mq _
    exact ⟨q,mq,P.refl _ mq,_,q,(C.entries _ _ _).2 ⟨⟨x,m,rfl⟩,mq⟩,mq,P.refl _ mq,(P.forcesEq_check C mq).2 rfl⟩

end
end Cotorsion.GBC.ForcingOrder
