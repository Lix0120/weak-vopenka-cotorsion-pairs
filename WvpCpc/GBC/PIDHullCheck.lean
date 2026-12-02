import WvpCpc.GBC.HullForcingOrder
import WvpCpc.GBC.PIDAtomicComparison

namespace Cotorsion.GBC.ClassHull.IsElementary
open Set ForcingOrder
open InverseSystem.Material (Expr)
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {T : ClassHull M classes} (E : T.IsElementary r Subtype.val)
variable (w : Model (T.mem r) (range (T.pred Subtype.val))) {P : ForcingOrder h} (Q : ForcingOrder w)
variable (C : P.CheckNames) (sel : C.checkClass ∈ T.classes) (hc : Q.carrier.1=P.carrier)
noncomputable section

private abbrev ckPred := T.pred Subtype.val ⟨C.checkClass,sel⟩

include E in
private theorem ckGraph (a b : T.sets) :
    w.opair a b ∈ ckPred C sel ↔ b.1=C.name a.1 := by
  change (w.opair a b).1 ∈ C.checkClass.1 ↔ _
  rw [E.opair w h,C.mem_checkClass]

private abbrev v := Expr.var (A:=ℕ)

include E in
private theorem imageExists (a : T.sets) : ∃ y, w.opair a y ∈ ckPred C sel := by
  let φ : SetFormula 1 := .ex 1 (.pred 0 (.pair (v 0) (v 1)))
  let K : Fin 1 → T.classes := fun _ => ⟨C.checkClass,sel⟩
  have tr := E.setFormula w h φ K (fun _ => 0) ![a]
  simp [φ,SetFormula.interpret,SetTerm.interpret,Function.update] at tr
  obtain ⟨y,hy,e⟩ := tr.2 ⟨_,C.mem_checkClass.2 rfl⟩
  exact ⟨⟨y,hy⟩,e⟩

private def ckLaw : SetFormula 1 :=
  let ck (x y : ℕ) : SetFormula 1 := .pred 0 (.pair (v x) (v y))
  let inside := SetFormula.exIn 5 (v 1) (ck 5 2)
  .all 1 (.all 2 (.all 3 (.all 4 ((ck 1 4).imp ((.mem (.pair (v 2) (v 3)) (v 4) : SetFormula 1).iff
    (inside.conj (.mem (v 3) (v 0))))))))

private theorem ckLaw_iff {A : Type*} {m : A → A → Prop} {d : Set (Set A)} (W : Model m d) (K : Set A) (ρ : ℕ → A) :
    ckLaw.interpret W (fun _ => K) ρ ↔ ∀ x a p u, W.opair x u ∈ K →
      (m (W.opair a p) u ↔ (∃ y, m y x ∧ W.opair y a ∈ K) ∧ m p (ρ 0)) := by
  simp [ckLaw,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update]

/-- Restriction of the graph of the check-name map to an elementary submodel. -/
def restrictCheckNames : Q.CheckNames := by
  let K := ckPred C sel
  have cK : K ∈ range (T.pred Subtype.val) := ⟨_,rfl⟩
  have exists' (a : T.sets) : ∃ y, Rel (T.mem r) K a y := by
    obtain ⟨y,e⟩ := E.imageExists w C sel a
    exact ⟨y,(w.rel_iff _).2 e⟩
  have only (a b d : T.sets) (ab : Rel (T.mem r) K a b) (ad : Rel (T.mem r) K a d) : b=d :=
    Subtype.ext (((E.ckGraph w C sel _ _).1 ((w.rel_iff _).1 ab)).trans ((E.ckGraph w C sel _ _).1 ((w.rel_iff _).1 ad)).symm)
  let f := w.classValue K
  have hit (a : T.sets) : w.opair a (f a) ∈ K := (w.rel_iff _).1 (w.classValue_rel (exists' a))
  have graph (a b : T.sets) : w.opair a b ∈ K ↔ f a=b :=
    ⟨fun ab => only a (f a) b ((w.rel_iff _).2 (hit a)) ((w.rel_iff _).2 ab),fun e => e ▸ hit a⟩
  refine ⟨f,w.classMap_classValue cK only,?_⟩
  let Z : Fin 1 → T.classes := fun _ => ⟨C.checkClass,sel⟩
  let t := ![Q.carrier]
  let σ : ℕ → Fin 1 := fun _ => 0
  have tr := E.setFormula w h ckLaw Z σ t
  have laws := (ckLaw_iff w K (t ∘ σ)).1 (tr.2 ((ckLaw_iff h _ _).2 (by
    intro x a p u xu
    change _ ∈ C.checkClass.1 at xu
    obtain rfl := C.mem_checkClass.1 xu
    change r (h.opair a p) (C.name x) ↔ (∃ y, r y x ∧ h.opair y a ∈ C.checkClass.1) ∧ r p Q.carrier.1
    simp only [C.mem_checkClass,hc,C.entries]
    exact and_congr_left fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm)))
  intro x a p
  simpa only [graph] using laws x a p (f x) (hit x)

include E hc in
theorem restrictCheckNames_val (a : T.sets) : ((E.restrictCheckNames w Q C sel hc).name a).1=C.name a.1 := by
  apply (E.ckGraph w C sel _ _).1
  change w.opair a (w.classValue (ckPred C sel) a) ∈ ckPred C sel
  obtain ⟨b,eb⟩ := E.imageExists w C sel a
  exact (w.rel_iff _).1 (w.classValue_rel ⟨b,(w.rel_iff _).2 eb⟩)

end
end Cotorsion.GBC.ClassHull.IsElementary
