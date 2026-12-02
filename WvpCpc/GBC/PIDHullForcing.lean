import WvpCpc.GBC.HullForcingOrder
import WvpCpc.GBC.PIDForcingSyntax

namespace Cotorsion.GBC.ClassHull.IsElementary
open Set ForcingOrder ForcingOrder.ForcingSyntax
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {T : ClassHull M classes} (E : T.IsElementary r Subtype.val)
variable (w : Model (T.mem r) (range (T.pred Subtype.val))) (P : ForcingOrder h) (Q : ForcingOrder w)
variable (hc : Q.carrier.1=P.carrier) (ho : Q.order.1=P.order) (sel : P.equalityClass ∈ T.classes)
noncomputable section

private abbrev atomPred := T.pred Subtype.val ⟨P.equalityClass,sel⟩

include E hc ho sel in
private theorem atomicLaw :
    ∀ a b p, T.mem r p Q.carrier → (pairCode (h:=w) (atomPred P sel) a b p ↔
      Q.Forth (pairCode (h:=w) (atomPred P sel)) p a b ∧ Q.Forth (fun y x => pairCode (h:=w) (atomPred P sel) x y) p b a) := by
  let σ := slot 1
  let x := ![Q.carrier,Q.order]
  let K : Fin 1 → T.classes := fun _ => ⟨P.equalityClass,sel⟩
  have tr := E.setFormula w h eqLaw K σ x
  apply (eqLaw_iff Q _ (x ∘ σ) rfl rfl).1 (tr.2 ?_)
  apply (eqLaw_iff P P.equalityClass.1 (Subtype.val ∘ x ∘ σ) hc ho).2
  have val : pairCode (h:=h) P.equalityClass.1=P.ForcesEq := by
    funext a b p
    exact propext mem_equalityClass
  rw [val]
  exact P.atomicEquality.unfold_eq

def restrictAtomicEquality : Q.AtomicEquality where
  eq := pairCode (h:=w) (atomPred P sel)
  definable ca cb cp := ((ca.pair w cb).pair w cp).preimage w (show atomPred P sel ∈ range (T.pred Subtype.val) from ⟨_,rfl⟩)
  unfold_eq := E.atomicLaw w P Q hc ho sel

include E hc ho sel in
theorem forcesEq_iff (a b p : T.sets) (mp : T.mem r p Q.carrier) : Q.ForcesEq a b p ↔ P.ForcesEq a.1 b.1 p.1 := by
  have eqv := Q.atomicEquality.unique (E.restrictAtomicEquality w P Q hc ho sel) (a:=a) (b:=b) mp
  apply eqv.trans
  change (w.opair (w.opair a b) p).1 ∈ P.equalityClass.1 ↔ _
  rw [E.opair w h,E.opair w h,mem_equalityClass]

private def environment {n : ℕ} (p : T.sets) (t : Fin n → T.sets) : ℕ → T.sets
  | 0 => Q.carrier
  | 1 => Q.order
  | 2 => p
  | i+3 => if b : i<n then t (Fin.rev ⟨i,b⟩) else p

include E hc ho sel in
/-- Forcing over a material elementary submodel agrees with forcing over the original model. -/
theorem forces_iff {n : ℕ} (φ : Elementary 0 n) (t : Fin n → T.sets) (p : T.sets) (mp : T.mem r p Q.carrier) :
    Q.Forces φ t p ↔ P.Forces φ (Subtype.val ∘ t) p.1 := by
  let σ (i : ℕ) : Fin (n+3) := ⟨i%(n+3),Nat.mod_lt _ (by omega)⟩
  let x : Fin (n+3) → T.sets := fun i => environment w Q p t i.1
  let K : Fin 1 → T.classes := fun _ => ⟨P.equalityClass,sel⟩
  have tr := E.setFormula w h (formula φ) K σ x
  have zero : (x ∘ σ) 0=Q.carrier := by simp [x,σ,environment]
  have one : (x ∘ σ) 1=Q.order := by simp [x,σ,environment,Nat.mod_eq_of_lt (show 1<n+3 by omega)]
  have two : (x ∘ σ) 2=p := by simp [x,σ,environment,Nat.mod_eq_of_lt (show 2<n+3 by omega)]
  have old (i : Fin n) : (x ∘ σ) (ForcingSyntax.slot i)=t i := by
    have lt := Nat.add_lt_add_right (Fin.rev i).isLt 3
    simp only [Function.comp_apply,x,σ,ForcingSyntax.slot,Nat.mod_eq_of_lt lt,environment,
      dif_pos (Fin.rev i).isLt,Fin.eta,Fin.rev_rev]
  have l := formula_iff Q (atomPred P sel) (fun a b z mz =>
    (E.restrictAtomicEquality w P Q hc ho sel).unique Q.atomicEquality (a:=a) (b:=b) mz) φ (x ∘ σ) zero one (two ▸ mp)
  have hr : r p.1 P.carrier := hc ▸ mp
  have t₂ : (Subtype.val ∘ x ∘ σ) 2=p.1 := congrArg Subtype.val two
  have tₙ : (fun i : Fin n => (Subtype.val ∘ x ∘ σ) (ForcingSyntax.slot i))=Subtype.val ∘ t :=
    funext fun i => congrArg Subtype.val (old i)
  have big := formula_iff P P.equalityClass.1 (fun _ _ _ _ => mem_equalityClass) φ (Subtype.val ∘ x ∘ σ)
    ((congrArg Subtype.val zero).trans hc) ((congrArg Subtype.val one).trans ho) (t₂.symm ▸ hr)
  rw [two,funext old] at l
  rw [t₂,tₙ] at big
  exact l.symm.trans (tr.trans big)

end
end Cotorsion.GBC.ClassHull.IsElementary
