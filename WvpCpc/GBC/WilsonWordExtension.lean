import WvpCpc.GBC.WilsonStageRestrictions

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Word
theorem snoc {n X b z : M} (f : IsFunction r n X b) (xz : r z X) : ∃ d,
    IsFunction r (h.successor n) X d ∧ Prefix h n d b ∧ h.value d n = z := by
  classical
  let C := {i | i = n}
  have c : C ∈ classes := h.classMap_id.equalizer h (h.classMap_const n)
  have g := Model.ClassMap.ite h c (h.classMap_const z) ((h.classMap_const b).apply h h.classMap_id)
  obtain ⟨_,d,fd,ev,_⟩ := g.onSet h (h.successor n)
  have endpt := (h.mem_successor n n).2 (Or.inl rfl)
  have last : h.value d n = z := by simpa [C] using ev n endpt
  have old (i : M) (hi : r i n) : h.value d i = h.value b i := by
    have ne : i ≠ n := fun e => h.mem_irrefl n (e ▸ hi)
    simpa [C,ne] using ev i ((h.mem_successor _ _).2 (Or.inr hi))
  refine ⟨d,h.IsFunction_of_values fd (fun i hi => ?_),old,last⟩
  rcases (h.mem_successor _ _).1 hi with rfl | hs
  · exact last ▸ xz
  · exact old _ hs ▸ h.value_mem f hs

end Word

namespace NaturalNumbers
variable (N : NaturalNumbers h)

private def Combined (X n b m c : M) : Prop :=
  ∃ k, r k N.set ∧ SubsetOf r n k ∧ ∃ d, IsFunction r k X d ∧ Word.Prefix h n d b ∧
    ∃ j, IsFunction r m k j ∧ ∀ l, r l m → h.value d (h.value j l) = h.value c l

private theorem combined_class (n X b : M) :
    {m | ∀ c, IsFunction r m X c → N.Combined X n b m c} ∈ classes := by
  let v := Expr.var (A := ℕ)
  let func (i t f : ℕ) := AlgebraFormula.function (k:=0) |>.call [v i,v t,v f]
  let pref (i d b : ℕ) : SetFormula 0 := .allIn 20 (v i) (.eq (.app (v d) (v 20)) (.app (v b) (v 20)))
  let p : SetFormula 0 := .all 10 ((func 0 1 10).imp (.exIn 11 (v 2) (.conj
    (.allIn 20 (v 3) (.mem (v 20) (v 11))) (.ex 12 (.conj (func 11 1 12) (.conj (pref 3 12 4)
    (.ex 13 (.conj (func 0 11 13) (.allIn 20 (v 0) (.eq (.app (v 12) (.app (v 13) (v 20))) (.app (v 10) (v 20))))))))))))
  let w : Fin 5 → M → M := ![id,fun _ => X,fun _ => N.set,fun _ => n,fun _ => b]
  have cls := h.formula_class p (K:=Fin.elim0) (fun i => Fin.elim0 i) w (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
  convert cls using 1
  ext m
  simp only [Set.mem_setOf_eq,p,pref,func,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.interpret_call,
    SetTerm.interpret,Function.update,v,GraphFormula.interpret_function]
  rfl

/-- A common finite support for two internal words. The word d extends b. -/
theorem combine {X n b m c : M} (hn : r n N.set) (fb : IsFunction r n X b)
    (hm : r m N.set) (fc : IsFunction r m X c) :
    ∃ k, r k N.set ∧ SubsetOf r n k ∧ ∃ d, IsFunction r k X d ∧ Word.Prefix h n d b ∧
      ∃ j, IsFunction r m k j ∧ ∀ l, r l m → h.value d (h.value j l) = h.value c l := by
  have H := N.induction_class (N.combined_class n X b) (fun c _ => by
    have j := h.IsFunction_of_values (h.identity_function h.emptySet) (fun x hx => (h.not_mem_empty x hx).elim (C := r (h.value (h.identity h.emptySet) x) n))
    exact ⟨n,hn,fun _ hz => hz,b,fb,fun _ _ => rfl,_,j,fun x hx => (h.not_mem_empty x hx).elim⟩) (fun l _ ih => by
    intro t ft
    have sub (a : M) : SubsetOf r a (h.successor a) := fun _ hz => (h.mem_successor _ _).2 (Or.inr hz)
    have last (a : M) := (h.mem_successor a a).2 (Or.inl rfl)
    have fl : IsFunction r l X (h.restrict t l) := h.restrict_function (fun i hi => h.value_mem ft (sub _ _ hi))
    obtain ⟨k,hk,nk,d,fd,pref,j,fj,map⟩ := ih _ fl
    obtain ⟨e,fe,ed,elast⟩ := Word.snoc fd (h.value_mem ft (last l))
    obtain ⟨p,fp,pj,plast⟩ := Word.snoc (h.IsFunction_of_values fj (fun i hi => sub _ _ (h.value_mem fj hi))) (last k)
    refine ⟨_,N.succ hk,fun z hz => sub _ z (nk z hz),e,fe,fun i hi => (ed _ (nk _ hi)).trans (pref _ hi),p,fp,?_⟩
    intro i hi
    rcases (h.mem_successor _ _).1 hi with rfl | il
    · rw [plast,elast]
    · rw [pj _ il,ed _ (h.value_mem fj il),map _ il,h.restrict_value _ il])
  exact H m hm c fc

end NaturalNumbers
end Cotorsion.GBC.Wilson
