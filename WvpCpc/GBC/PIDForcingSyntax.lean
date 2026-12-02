import WvpCpc.GBC.PIDAtomicComparison
import WvpCpc.GBC.PIDFormulaForcing

namespace Cotorsion.GBC.ForcingOrder.ForcingSyntax
open InverseSystem.Material (Expr)
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (P : ForcingOrder h)
noncomputable section
private abbrev v := Expr.var (A:=ℕ)
abbrev pairCode (K : Set M) (a b p : M) := h.opair (h.opair a b) p ∈ K

private def le (x y : ℕ) : SetFormula 1 := .mem (.pair (v x) (v y)) (v 1)
private def eqAt (x y p : ℕ) : SetFormula 1 := .pred 0 (.pair (.pair (v x) (v y)) (v p))
private def entry (x p a : ℕ) : SetFormula 1 := .mem (.pair (v x) (v p)) (v a)

/-- The two directions in the recursive definition of equality. The parameters are P, ≤, p, a, b. -/
def forth (rev : Bool) : SetFormula 1 :=
  let other : SetFormula 1 := if rev then eqAt 9 5 8 else eqAt 5 9 8
  let hit := SetFormula.ex 9 (.ex 10 ((entry 9 10 4).conj
    ((.mem (v 10) (v 0) : SetFormula 1).conj ((le 8 10).conj other))))
  let find := SetFormula.exIn 8 (v 0) ((le 8 7).conj hit)
  .all 5 (.all 6 (.all 7 ((entry 5 6 3).imp
    ((.mem (v 6) (v 0) : SetFormula 1).imp ((.mem (v 7) (v 0) : SetFormula 1).imp
      ((le 7 2).imp ((le 7 6).imp find)))))))

theorem forth_iff (K : Set M) (ρ : ℕ → M) (hc : ρ 0=P.carrier) (ho : ρ 1=P.order) (rev : Bool) :
    (forth rev).interpret h (fun _ => K) ρ ↔ P.Forth
      (fun x y t => if rev then pairCode (h:=h) K y x t else pairCode (h:=h) K x y t) (ρ 2) (ρ 3) (ρ 4) := by
  cases rev <;> simp [forth,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,eqAt,
    entry,le,Forth,ForcingOrder.Le,hc,ho]

def eqLaw : SetFormula 1 :=
  .all 3 (.all 4 (SetFormula.allIn 2 (v 0) ((eqAt 3 4 2).iff
    ((forth false).conj ((forth true).call [v 0,v 1,v 2,v 4,v 3])))))

theorem eqLaw_iff (K : Set M) (ρ : ℕ → M) (hc : ρ 0=P.carrier) (ho : ρ 1=P.order) :
    eqLaw.interpret h (fun _ => K) ρ ↔ ∀ a b p, r p P.carrier →
      (pairCode (h:=h) K a b p ↔ P.Forth (pairCode (h:=h) K) p a b ∧ P.Forth (fun y x => pairCode (h:=h) K x y) p b a) := by
  unfold eqLaw
  simp only [SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call]
  simp (disch := simp [SetTerm.interpret,Function.update,hc,ho]) [forth_iff P,eqAt,SetFormula.interpret,SetTerm.interpret,Function.update,hc]

/-- Membership of names, in the language with an atomic equality predicate. -/
def memName : SetFormula 1 :=
  let hit := SetFormula.ex 7 (.ex 8 ((entry 7 8 4).conj ((.mem (v 8) (v 0) : SetFormula 1).conj
    ((le 6 8).conj (eqAt 3 7 6)))))
  SetFormula.allIn 5 (v 0) ((le 5 2).imp (SetFormula.exIn 6 (v 0) ((le 6 5).conj hit)))

theorem memName_iff (K : Set M) (ρ : ℕ → M) (hc : ρ 0=P.carrier) (ho : ρ 1=P.order)
    (ag : ∀ a b p, r p P.carrier → (pairCode (h:=h) K a b p ↔ P.ForcesEq a b p)) :
    memName.interpret h (fun _ => K) ρ ↔ P.ForcesMem (ρ 3) (ρ 4) (ρ 2) := by
  simp only [memName,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,entry,le,eqAt]
  simp [SetFormula.interpret,SetTerm.interpret,Function.update,hc,ho,ForcesMem,ForcingOrder.Le]
  constructor <;> intro F q mq qp <;> obtain ⟨t,mt,tq,y,s,e,ms,ts,xy⟩ := F q mq qp
  · exact ⟨t,mt,tq,y,s,e,ms,ts,(ag _ _ _ mt).1 xy⟩
  · exact ⟨t,mt,tq,y,s,e,ms,ts,(ag _ _ _ mt).2 xy⟩

def slot {n : ℕ} (i : Fin n) := (Fin.rev i).val+3

def formula : {n : ℕ} → Elementary 0 n → SetFormula 1
  | _, .falsum => .falsum
  | _, .eq i j => eqAt (slot i) (slot j) 2
  | _, .mem i j => memName.call [v 0,v 1,v 2,v (slot i),v (slot j)]
  | _, .pred i _ => i.elim0
  | n, .imp φ ψ =>
      let σ := Function.update v 2 (v (n+3))
      SetFormula.allIn (n+3) (v 0) ((le (n+3) 2).imp (((formula φ).apply σ).imp ((formula ψ).apply σ)))
  | n, .all φ => .all (n+3) (formula φ)

theorem formula_iff (K : Set M)
    (ag : ∀ a b p, r p P.carrier → (pairCode (h:=h) K a b p ↔ P.ForcesEq a b p))
    {n : ℕ} (φ : Elementary 0 n) (ρ : ℕ → M) (hc : ρ 0=P.carrier) (ho : ρ 1=P.order) (mp : r (ρ 2) P.carrier) :
    (formula φ).interpret h (fun _ => K) ρ ↔ P.Forces φ (fun i => ρ (slot i)) (ρ 2) := by
  induction φ generalizing ρ with
  | falsum => rfl
  | eq i j => exact ag _ _ _ mp
  | mem i j =>
    simp only [formula,SetFormula.interpret_call]
    exact memName_iff P K _ hc ho ag
  | pred i _ => exact i.elim0
  | @imp n φ ψ ih jh =>
    let S (z : M) (i : ℕ) := SetTerm.interpret h (Function.update v 2 (v (n+3)) i) (Function.update ρ (n+3) z)
    have h0 (z : M) : S z 0=P.carrier := by simpa [S,SetTerm.interpret,Function.update] using hc
    have h1 (z : M) : S z 1=P.order := by simpa [S,SetTerm.interpret,Function.update] using ho
    have h2 (z : M) : S z 2=z := by simp [S,SetTerm.interpret,Function.update]
    have hs (z : M) (i : Fin n) : S z (slot i)=ρ (slot i) := by
      have lt : slot i < n+3 := Nat.add_lt_add_right (Fin.rev i).isLt 3
      have ne : slot i≠2 := by unfold slot; omega
      change SetTerm.interpret h (Function.update v 2 (v (n+3)) (slot i)) _=_
      rw [Function.update_of_ne ne]
      exact Function.update_of_ne (Nat.ne_of_lt lt) ..
    have vals (z : M) : (fun i : Fin n => S z (slot i))=(fun i => ρ (slot i)) := funext (hs z)
    simp only [formula,SetFormula.allIn,SetFormula.interpret,le,SetTerm.interpret,Function.update_self]
    change (∀ z, r z (Function.update ρ (n+3) z 0) → r (h.opair z (Function.update ρ (n+3) z 2)) (Function.update ρ (n+3) z 1) →
      (formula φ).interpret h (fun _ => K) (S z) → (formula ψ).interpret h (fun _ => K) (S z)) ↔ _
    simp only [Function.update_of_ne (show 0≠n+3 by omega),Function.update_of_ne (show 1≠n+3 by omega),
      Function.update_of_ne (show 2≠n+3 by omega),hc,ho]
    constructor
    · intro f z mz zp a
      have t := f z mz zp ((ih (S z) (h0 z) (h1 z) ((h2 z).symm ▸ mz)).2 (by simpa only [h2,vals] using a))
      simpa only [h2,vals] using (jh (S z) (h0 z) (h1 z) ((h2 z).symm ▸ mz)).1 t
    · intro f z mz zp a
      apply (jh (S z) (h0 z) (h1 z) ((h2 z).symm ▸ mz)).2
      rw [h2,vals]
      apply f z mz zp
      simpa only [h2,vals] using (ih (S z) (h0 z) (h1 z) ((h2 z).symm ▸ mz)).1 a
  | @all n φ ih =>
    let S (z : M) := Function.update ρ (n+3) z
    have h0 (z : M) : S z 0=P.carrier := by simpa [S,Function.update] using hc
    have h1 (z : M) : S z 1=P.order := by simpa [S,Function.update] using ho
    have h2 (z : M) : S z 2=ρ 2 := by simp [S,Function.update]
    have vals (z : M) : (fun i : Fin (n+1) => S z (slot i))=Fin.cons z (fun i => ρ (slot i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [slot,S,Fin.rev_zero]
      · have lt : slot j < n+3 := Nat.add_lt_add_right (Fin.rev j).isLt 3
        change Function.update ρ (n+3) z ((Fin.rev j.succ).val+3)=ρ (slot j)
        rw [Fin.rev_succ]
        exact Function.update_of_ne (Nat.ne_of_lt lt) ..
    change (∀ z, (formula φ).interpret h (fun _ => K) (S z)) ↔ ∀ z, P.Forces φ (Fin.cons z (fun i => ρ (slot i))) (ρ 2)
    exact forall_congr' (fun z => by simpa only [h2,vals] using ih (S z) (h0 z) (h1 z) ((h2 z).symm ▸ mp))

end
end Cotorsion.GBC.ForcingOrder.ForcingSyntax
