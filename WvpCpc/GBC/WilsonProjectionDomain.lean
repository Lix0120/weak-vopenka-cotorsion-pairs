import WvpCpc.GBC.WilsonFixedStages

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

include h in
theorem value_absolute {D : M} (tr : TransitiveSet r D) {f x y : Members D r} :
    ValueOf (memberRel D r) f x y ↔ ValueOf r f.1 x.1 y.1 := by
  constructor
  · intro e t
    constructor
    · intro ht
      obtain ⟨b,hb,hb'⟩ := (e ⟨t,tr _ y.2 _ ht⟩).1 ht
      exact ⟨b.1,(entry_absolute tr).1 hb,hb'⟩
    · rintro ⟨b,hb,ht⟩
      have bm := (pair_parts_mem (h := h) tr (tr _ f.2 _ (h.graphEntry_iff.1 hb))).2
      exact (e ⟨t,tr _ bm _ ht⟩).2 ⟨⟨b,bm⟩,(entry_absolute tr).2 hb,ht⟩
  · intro e t
    constructor
    · intro ht
      obtain ⟨b,hb,ht'⟩ := (e t.1).1 ht
      have bm := (pair_parts_mem (h := h) tr (tr _ f.2 _ (h.graphEntry_iff.1 hb))).2
      exact ⟨⟨b,bm⟩,(entry_absolute tr).2 hb,ht'⟩
    · rintro ⟨b,hb,ht⟩
      exact (e t.1).2 ⟨b.1,(entry_absolute tr).1 hb,ht⟩

structure ClosedDomain (h : Model r classes) (D : M) : Prop where
  trans : TransitiveSet r D
  pair : ∀ a, r a D → ∀ b, r b D → r (h.opair a b) D
  value : ∀ f, r f D → ∀ x, r x D → r (h.value f x) D

namespace ClosedDomain
variable {D : M} (L : ClosedDomain h D)
include L

theorem eval_mem {A : Type} (t : Expr A) (v : A → M) (hv : ∀ i,r (v i) D) : r (SetTerm.interpret h t v) D := by
  induction t with
  | var i => exact hv i
  | pair a b ih bh => exact L.pair _ ih _ bh
  | app a b ih bh => exact L.value _ ih _ bh

open private Cotorsion.GBC.SetTerm.wrap from WvpCpc.GBC.SetTerms

theorem term {α : Type} (t : Expr α) {n : ℕ} (ρ : α → Fin n) (z : Fin n) (v : Fin n → Members D r) :
    (SetTerm.formula (k:=0) t ρ z).realize (memberRel D r) Fin.elim0 v ↔
      (v z).1 = SetTerm.interpret h t (fun i => (v (ρ i)).1) := by
  induction t generalizing n with
  | var i => exact Subtype.ext_iff
  | pair a b ih bh =>
    simp only [SetTerm.formula,Cotorsion.GBC.SetTerm.wrap,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_ordered,ih,bh,ordered_absolute L.trans,h.ordered_iff]
    change (∃ (x y : Members D r), x.1 = _ ∧ y.1 = _ ∧ (v z).1 = h.opair x.1 y.1) ↔ _
    exact ⟨fun ⟨_,_,e,f,g⟩ => by rw [e,f] at g; exact g,fun H => ⟨⟨_,L.eval_mem a _ (fun i => (v (ρ i)).2)⟩,⟨_,L.eval_mem b _ (fun i => (v (ρ i)).2)⟩,rfl,rfl,H⟩⟩
  | app a b ih bh =>
    simp only [SetTerm.formula,Cotorsion.GBC.SetTerm.wrap,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_valueOf,ih,bh,value_absolute (h:=h) L.trans,h.valueOf_iff]
    change (∃ (x y : Members D r), x.1 = _ ∧ y.1 = _ ∧ (v z).1 = h.value x.1 y.1) ↔ _
    exact ⟨fun ⟨_,_,e,f,g⟩ => by rw [e,f] at g; exact g,fun H => ⟨⟨_,L.eval_mem a _ (fun i => (v (ρ i)).2)⟩,⟨_,L.eval_mem b _ (fun i => (v (ρ i)).2)⟩,rfl,rfl,H⟩⟩

end ClosedDomain

private def boundAt : {n k : ℕ} → Elementary 0 n → (Fin n → Fin k) → Fin k → Elementary 0 k
  | _,_,.falsum,_,_ => .falsum
  | _,_,.eq i j,ρ,_ => .eq (ρ i) (ρ j)
  | _,_,.mem i j,ρ,_ => .mem (ρ i) (ρ j)
  | _,_,.pred i _,_,_ => i.elim0
  | _,_,.imp p q,ρ,d => .imp (boundAt p ρ d) (boundAt q ρ d)
  | _,_,.all p,ρ,d => .all ((Elementary.mem 0 d.succ).imp (boundAt p (Fin.cons 0 (Fin.succ ∘ ρ)) d.succ))

private theorem boundAt_iff {D V : M} (tr : TransitiveSet r V) (dV : r D V) {n k : ℕ}
    (φ : Elementary 0 n) (v : Fin k → Members V r) (ρ : Fin n → Fin k) (d : Fin k) (hd : (v d).1 = D)
    (a : Fin n → Members D r) (e : ∀ i, (v (ρ i)).1 = (a i).1) :
    (boundAt φ ρ d).realize (memberRel V r) Fin.elim0 v ↔ φ.realize (memberRel D r) Fin.elim0 a := by
  induction φ generalizing k with
  | falsum => rfl
  | eq i j => exact Subtype.ext_iff.trans ((by rw [e i,e j] : (v (ρ i)).1 = (v (ρ j)).1 ↔ (a i).1 = (a j).1).trans Subtype.ext_iff.symm)
  | mem i j => change r _ _ ↔ r _ _; rw [e i,e j]
  | pred i _ => exact i.elim0
  | imp _ _ ih jh => exact imp_congr (ih v ρ d hd a e) (jh v ρ d hd a e)
  | all p ih =>
    have step (x : Members V r) (hx : r x.1 D) := ih (Fin.cons x v) (Fin.cons 0 (Fin.succ ∘ ρ)) d.succ hd (Fin.cons ⟨x.1,hx⟩ a)
      (fun i => Fin.cases rfl (fun i => e i) i)
    constructor
    · intro L x
      let y : Members V r := ⟨x.1,tr _ dV _ x.2⟩
      exact (step y x.2).1 (L y (show r x.1 (v d).1 from hd.symm ▸ x.2))
    · intro L y hy
      exact (step y (hd ▸ hy)).2 (L _)

namespace LocalEmbedding
variable {V W j D : M} (J : LocalEmbedding h V W j)
include J

theorem on_level (dV : r D V) {n : ℕ} (φ : Elementary 0 n) (a : Fin n → Members D r) :
    φ.realize (memberRel D r) Fin.elim0 a ↔ φ.realize (memberRel (h.value j D) r) Fin.elim0
      (fun i => ⟨h.value j (a i).1,(J.mem (J.source _ dV _ (a i).2) dV).1 (a i).2⟩) := by
  let v : Fin (n+1) → Members V r := Fin.cons ⟨D,dV⟩ (fun i => ⟨(a i).1,J.source _ dV _ (a i).2⟩)
  have E := J.elementary (boundAt φ Fin.succ 0) v
  exact (boundAt_iff J.source dV φ v Fin.succ 0 rfl a (fun _ => rfl)).symm.trans (E.trans
    (boundAt_iff J.target (h.value_mem J.func dV) φ _ Fin.succ 0 rfl _ (fun _ => rfl)))

private def closedF (op : Fin 4 → Fin 4 → Fin 4 → Elementary 0 4) : Elementary 0 1 :=
  .all ((Elementary.mem 0 1).imp (.all ((Elementary.mem 0 2).imp (Elementary.ex ((Elementary.mem 0 3).conj (op 2 1 0))))))

omit J in
private theorem closedF_iff {A : Type u} {m : A → A → Prop} (op : Fin 4 → Fin 4 → Fin 4 → Elementary 0 4)
    (P : A → A → A → Prop) (ev : ∀ v : Fin 4 → A,(op 2 1 0).realize m Fin.elim0 v ↔ P (v 2) (v 1) (v 0)) (v : Fin 1 → A) :
    (closedF op).realize m Fin.elim0 v ↔ ∀ x, m x (v 0) → ∀ y, m y (v 0) → ∃ z, m z (v 0) ∧ P x y z := by
  simp only [closedF,Elementary.realize,Elementary.realize_ex,Elementary.realize_conj,ev]
  rfl

theorem closedDomain (dV : r D V) (L : ClosedDomain h D) : ClosedDomain h (h.value j D) := by
  let v : Fin 1 → Members V r := ![⟨D,dV⟩]
  let w : Fin 1 → Members W r := fun i => ⟨h.value j (v i),(h.value_mem J.func (v i).2)⟩
  have tD := J.map_transitive dV L.trans
  refine ⟨tD,?_,?_⟩
  · have src := (closedF_iff Elementary.ordered (OrderedPair (memberRel V r)) (fun f => Elementary.realize_ordered _ _ f 2 1 0) v).2
      (fun x hx y hy => ⟨⟨_,J.source _ dV _ (L.pair _ hx _ hy)⟩,L.pair _ hx _ hy,(ordered_absolute J.source).2 (h.is_opair _ _)⟩)
    have f := (closedF_iff Elementary.ordered (OrderedPair (memberRel W r)) (fun f => Elementary.realize_ordered _ _ f 2 1 0) w).1 ((J.elementary _ v).1 src)
    intro a ha b hb
    obtain ⟨z,hz,e⟩ := f ⟨a,J.target _ (w 0).2 _ ha⟩ ha ⟨b,J.target _ (w 0).2 _ hb⟩ hb
    exact (h.ordered_iff.1 ((ordered_absolute J.target).1 e)) ▸ hz
  · have src := (closedF_iff Elementary.valueOf (ValueOf (memberRel V r)) (fun f => Elementary.realize_valueOf _ _ f 2 1 0) v).2
      (fun x hx y hy => ⟨⟨_,J.source _ dV _ (L.value _ hx _ hy)⟩,L.value _ hx _ hy,(value_absolute (h:=h) J.source).2 (h.valueOf_iff.2 rfl)⟩)
    have f := (closedF_iff Elementary.valueOf (ValueOf (memberRel W r)) (fun f => Elementary.realize_valueOf _ _ f 2 1 0) w).1 ((J.elementary _ v).1 src)
    intro a ha b hb
    obtain ⟨z,hz,e⟩ := f ⟨a,J.target _ (w 0).2 _ ha⟩ ha ⟨b,J.target _ (w 0).2 _ hb⟩ hb
    exact (h.valueOf_iff.1 ((value_absolute (h:=h) J.target).1 e)) ▸ hz
end LocalEmbedding

theorem RankData.closedDomain (R : RankData h) {δ : M} (od : OrdinalIn r δ) (limit : ∀ i,r i δ → r (h.successor i) δ) :
    ClosedDomain h (R.level δ) := by
  have pair (a b : M) (ha : r a (R.level δ)) (hb : r b (R.level δ)) : r (h.upair a b) (R.level δ) := by
    apply (R.step δ od _).2
    have bound {a b : M} (le : r (R.rank a) (R.rank b) ∨ R.rank a = R.rank b) (lt : r (R.rank b) δ) :
        ∃ i, r i δ ∧ r a (R.level i) ∧ r b (R.level i) := by
      refine ⟨_,limit _ lt,(R.mem_level (h.successor_ordinal (R.ordinal b))).2 ((h.mem_successor _ _).2 le.symm),?_⟩
      exact (R.mem_level (h.successor_ordinal (R.ordinal b))).2 ((h.mem_successor _ _).2 (Or.inl rfl))
    have ex : ∃ i,r i δ ∧ r a (R.level i) ∧ r b (R.level i) := by
      rcases h.ordinal_trichotomy (R.ordinal a) (R.ordinal b) with le | eq | gt
      · exact bound (.inl le) ((R.mem_level od).1 hb)
      · exact bound (.inr eq) ((R.mem_level od).1 hb)
      · obtain ⟨i,hi,hb',ha'⟩ := bound (.inl gt) ((R.mem_level od).1 ha)
        exact ⟨i,hi,ha',hb'⟩
    obtain ⟨i,hi,ha',hb'⟩ := ex
    exact ⟨i,hi,fun _ hz => (h.mem_upair.1 hz).elim (fun e => e ▸ ha') (fun e => e ▸ hb')⟩
  refine ⟨R.level_transitive od,fun a ha b hb => pair _ _ (pair _ _ ha ha) (pair _ _ ha hb),?_⟩
  intro f hf x _
  obtain ⟨i,hi,inc⟩ := (R.step δ od f).1 hf
  have tr := R.level_transitive (Model.ordinal_mem od hi)
  refine (R.step δ od _).2 ⟨i,hi,?_⟩
  intro t ht
  obtain ⟨b,eb,bt⟩ := (h.valueOf_iff.2 rfl t).1 ht
  exact tr _ (pair_parts_mem (h:=h) tr (inc _ (h.graphEntry_iff.1 eb))).2 _ bt

end
end Cotorsion.GBC.Wilson
