import WvpCpc.GBC.WilsonProjectionDomain

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Interpretation of a set formula with its set quantifiers restricted to D. -/
def inside (h : Model r classes) (D : M) : SetFormula 0 → (ℕ → M) → Prop
  | .eq a b,v => SetTerm.interpret h a v = SetTerm.interpret h b v
  | .mem a b,v => r (SetTerm.interpret h a v) (SetTerm.interpret h b v)
  | .pred i _,_ => i.elim0
  | .falsum,_ => False
  | .conj p q,v => inside h D p v ∧ inside h D q v
  | .disj p q,v => inside h D p v ∨ inside h D q v
  | .imp p q,v => inside h D p v → inside h D q v
  | .iff p q,v => inside h D p v ↔ inside h D q v
  | .all i p,v => ∀ x,r x D → inside h D p (Function.update v i x)
  | .ex i p,v => ∃ x,r x D ∧ inside h D p (Function.update v i x)
  | .apply p args,v => inside h D p (fun i => SetTerm.interpret h (args i) v)

namespace ClosedDomain
variable {D : M} (L : ClosedDomain h D)
include L
open private Cotorsion.GBC.SetFormula.atom₂ Cotorsion.GBC.SetFormula.underBinder Cotorsion.GBC.SetFormula.env_underBinder from WvpCpc.GBC.SetFormula

private theorem atom {n : ℕ} (v : Fin n → Members D r) (a b : Expr (Fin n))
    (f : Fin (n+2) → Fin (n+2) → Elementary 0 (n+2)) (P : M → M → Prop)
    (ev : ∀ x y : Members D r,(f 1 0).realize (memberRel D r) Fin.elim0 (Fin.cons y (Fin.cons x v)) ↔ P x.1 y.1) :
    (Cotorsion.GBC.SetFormula.atom₂ a b f).realize (memberRel D r) Fin.elim0 v ↔
      P (SetTerm.interpret h a (fun i => (v i).1)) (SetTerm.interpret h b (fun i => (v i).1)) := by
  simp only [Cotorsion.GBC.SetFormula.atom₂,Elementary.realize_ex,Elementary.realize_conj,L.term,ev]
  change (∃ x y : Members D r,x.1 = _ ∧ y.1 = _ ∧ P x.1 y.1) ↔ _
  exact ⟨fun ⟨_,_,ex,ey,hx⟩ => by rwa [ex,ey] at hx,fun hx => ⟨⟨_,L.eval_mem a _ (fun i => (v i).2)⟩,⟨_,L.eval_mem b _ (fun i => (v i).2)⟩,rfl,rfl,hx⟩⟩

theorem interpret (p : SetFormula 0) {n : ℕ} (σ : ℕ → Expr (Fin n)) (v : Fin n → Members D r) :
    (p.compile σ).realize (memberRel D r) Fin.elim0 v ↔
      inside h D p (fun j => SetTerm.interpret h (σ j) (fun i => (v i).1)) := by
  induction p generalizing n with
  | eq a b => exact (L.atom v _ _ Elementary.eq (· = ·) (fun _ _ => Subtype.ext_iff)).trans (by simp only [inside,SetTerm.interpret_subst])
  | mem a b => exact (L.atom v _ _ Elementary.mem r (fun _ _ => Iff.rfl)).trans (by simp only [inside,SetTerm.interpret_subst])
  | pred i _ => exact i.elim0
  | falsum => rfl
  | conj p q ih bh => exact (Elementary.realize_conj ..).trans (and_congr (ih _ _) (bh _ _))
  | disj p q ih bh => exact (Elementary.realize_disj ..).trans (or_congr (ih _ _) (bh _ _))
  | imp p q ih bh => exact imp_congr (ih _ _) (bh _ _)
  | iff p q ih bh => exact (Elementary.realize_iff ..).trans (iff_congr (ih _ _) (bh _ _))
  | all i p ih =>
    have pt (x : Members D r) := ih (Cotorsion.GBC.SetFormula.underBinder σ i) (Fin.cons x v)
    have eq (x : Members D r) : (fun j => ((Fin.cons x v : Fin (n+1) → Members D r) j).1) = Fin.cons x.1 (fun i => (v i).1) := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    simp only [eq,Cotorsion.GBC.SetFormula.env_underBinder] at pt
    exact ⟨fun e x hx => (pt ⟨x,hx⟩).1 (e _),fun e x => (pt x).2 (e _ x.2)⟩
  | ex i p ih =>
    have pt (x : Members D r) := ih (Cotorsion.GBC.SetFormula.underBinder σ i) (Fin.cons x v)
    have eq (x : Members D r) : (fun j => ((Fin.cons x v : Fin (n+1) → Members D r) j).1) = Fin.cons x.1 (fun i => (v i).1) := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    simp only [eq,Cotorsion.GBC.SetFormula.env_underBinder] at pt
    exact (Elementary.realize_ex ..).trans ⟨fun ⟨x,e⟩ => ⟨x.1,x.2,(pt x).1 e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,(pt _).2 e⟩⟩
  | apply p args ih => simpa only [SetFormula.compile,inside,SetTerm.interpret_subst] using ih (fun i => SetTerm.subst σ (args i)) v

end ClosedDomain

namespace LocalEmbedding
variable {V W j D : M} (J : LocalEmbedding h V W j)
include J

theorem transfer_inside (dV : r D V) (L : ClosedDomain h D) {n : ℕ} (p : SetFormula 0)
    (ρ : ℕ → Fin n) (v : Fin n → M) (hv : ∀ i,r (v i) D) :
    inside h D p (v ∘ ρ) ↔ inside h (h.value j D) p (h.value j ∘ v ∘ ρ) := by
  let σ : ℕ → Expr (Fin n) := Expr.var ∘ ρ
  let a : Fin n → Members D r := fun i => ⟨_,hv i⟩
  exact (L.interpret p σ a).symm.trans ((J.on_level dV (p.compile σ) a).trans ((J.closedDomain dV L).interpret p σ _))

theorem value_in_domain (dV : r D V) (L : ClosedDomain h D) {f x : M} (hf : r f D) (hx : r x D) :
    h.value j (h.value f x) = h.value (h.value j f) (h.value j x) := by
  let a : Fin 3 → Members V r := ![⟨f,J.source _ dV _ hf⟩,⟨x,J.source _ dV _ hx⟩,⟨h.value f x,J.source _ dV _ (L.value _ hf _ hx)⟩]
  have e := J.elementary (Elementary.valueOf 0 1 2) a
  have src := (Elementary.realize_valueOf _ (Fin.elim0 : Fin 0 → Set (Members V r)) a 0 1 2).2 ((value_absolute (h:=h) J.source).2 (h.valueOf_iff.2 rfl))
  exact h.valueOf_iff.1 ((value_absolute (h:=h) J.target).1 ((Elementary.realize_valueOf _ _ _ 0 1 2).1 (e.1 src)))

end LocalEmbedding
end
end Cotorsion.GBC.Wilson
