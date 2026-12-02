import WvpCpc.Colorings.BooleanGuessing

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u
variable {B D : Type u} [CompleteBooleanAlgebra B]
noncomputable section

def masked (C : Set D) (a : D → B) (x : D) : B := by classical exact if x ∈ C then a x else ⊥

theorem eqAt_masked (C : Set D) {a a' : D → B} {q : B} (h : EqAt q a a') :
    EqAt q (masked C a) (masked C a') := by
  apply eqAt_of_inf
  intro x
  by_cases hx : x ∈ C
  · simpa [masked,hx] using eqAt_inf h x
  · simp [masked,hx]

private theorem le_mem' {p : B} {a a' : D → B} (h : EqAt p a a') {x : D} (hx : p ≤ a x) : p ≤ a' x :=
  (inf_eq_left.mpr hx).symm.le.trans (h.1 x)

inductive QueryIndex
  | bound
  | missed
  | pair (n : ℕ)
  | cut (n : ℕ)

instance : Countable QueryIndex := by
  let f : QueryIndex → Bool ⊕ (ℕ × Bool)
    | .bound => .inl false | .missed => .inl true | .pair n => .inr (n,false) | .cut n => .inr (n,true)
  exact Function.Injective.countable (f := f) (fun a b h => by cases a <;> cases b <;> simp_all [f])

variable [SemilatticeSup D]

def query (c : Coloring D) : QueryIndex → Relation B D
  | .bound => {
    holds := fun q a _ x _ _ => AboveAt q a x
    mono := fun h H z hz => H z (fun hh => hz (bot_unique ((inf_le_inf_right _ h).trans hh.le)))
    congr := fun eq _ H z hz => H z (fun h => hz ((eqAt_inf eq z).symm.trans h)) }
  | .missed => {
    holds := fun q a _ x _ _ => ∀ z, x ≤ z → q ⊓ a z = ⊥
    mono := fun h H z hz => bot_unique ((inf_le_inf_right _ h).trans (H z hz).le)
    congr := fun eq _ H z hz => (eqAt_inf eq z).symm.trans (H z hz) }
  | .pair n => {
    holds := fun q a _ x y _ => q ≤ a x ∧ q ≤ a y ∧ x ≤ y ∧ n < c.c x y
    mono := fun h H => ⟨h.trans H.1,h.trans H.2.1,H.2.2⟩
    congr := fun eq _ H => ⟨le_mem' eq H.1,le_mem' eq H.2.1,H.2.2⟩ }
  | .cut n => {
    holds := fun q a e _ _ h => EqAt q h (masked (c.B n e) a)
    mono := fun h H => eqAt_mono h H
    congr := fun eq eq' H => eqAt_trans (And.symm eq') (eqAt_trans H (eqAt_masked _ eq)) }

namespace GuessingAt
variable {b : B} {d : D} {c : Coloring D} (N : GuessingAt (query (B := B) c) b d)

theorem bound_in {q : B} {a : D → B} (hb : q ≤ b) (hq : q ≠ ⊥) (hm : q ≤ N.M a) (y : D) (h : AboveAt q a y) :
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ x, r ≤ N.E x ∧ AboveAt r a x := by
  obtain ⟨r,hr,hn,x,_,_,hx,_,_,hx'⟩ := N.elementary .bound (e := d) (x := y) (y := d) (h := a) hb hq hm (hb.trans N.param) h
  exact ⟨r,hr,hn,x,hx,hx'⟩

theorem cut_in {q : B} {a : D → B} {y : D} (n : ℕ) (hb : q ≤ b) (hq : q ≠ ⊥) (ha : q ≤ N.M a) (hy : q ≤ N.E y) :
    ∃ r ≤ q, r ≠ ⊥ ∧ r ≤ N.M (masked (c.B n y) a) := by
  obtain ⟨r,hr,hn,_,_,v,_,_,hm,he⟩ := N.elementary (.cut n) (e := y) (x := d) (y := d) hb hq ha hy (eqAt_refl _ (masked (c.B n y) a))
  exact ⟨r,hr,hn,N.extensional (hr.trans hb) he hm⟩

theorem reflect_cof {q : B} {a : D → B} (hb : q ≤ b) (ha : q ≤ N.M a) (hc : CofinalIn q N.E a) :
    ∀ x, q ≤ ⨆ y : Ici x, a y.val := by
  intro x
  by_contra H
  let t := q ⊓ (⨆ y : Ici x, a y.val)ᶜ
  have ht : t ≠ ⊥ := fun h => H (disjoint_compl_right_iff.mp (disjoint_iff.mpr h))
  have hm (y : D) (hxy : x ≤ y) : t ⊓ a y = ⊥ := disjoint_iff.mp ((disjoint_compl_left.mono_left
    (show t ≤ _ from inf_le_right)).mono_right (le_iSup (fun y : Ici x => a y.val) ⟨y,hxy⟩))
  have tq : t ≤ q := inf_le_left
  obtain ⟨r,hr,hn,y,_,_,ey,_,_,miss⟩ := N.elementary .missed (e := d) (x := x) (y := d) (h := a)
    (tq.trans hb) ht (tq.trans ha) ((tq.trans hb).trans N.param) hm
  obtain ⟨z,hz⟩ := dense_iSup (fun z : Ici y => a z.val) ((le_inf (hr.trans tq) ey).trans (hc y)) hn
  exact hz (miss z.val z.prop)

theorem reflect_bound {q : B} {a : D → B} (n : ℕ) (hb : q ≤ b) (ha : q ≤ N.M a)
    (h : ∀ r ≤ q, r ≠ ⊥ → ∀ x y, r ≤ N.E x → r ≤ a x → r ≤ N.E y → r ≤ a y → x ≤ y → c.c x y ≤ n) :
    ∀ x y, x ≤ y → n < c.c x y → q ⊓ a x ⊓ a y = ⊥ := by
  intro x y hxy lt
  by_contra hn
  let t := q ⊓ a x ⊓ a y
  have tq : t ≤ q := (show t ≤ q ⊓ a x from inf_le_left).trans inf_le_left
  have pair : (query (B := B) c (.pair n)).holds t a d x y a :=
    ⟨(show t ≤ q ⊓ a x from inf_le_left).trans inf_le_right,inf_le_right,hxy,lt⟩
  obtain ⟨r,hr,hn',x',y',_,hx,hy,_,hp⟩ := N.elementary (.pair n) (tq.trans hb) hn (tq.trans ha) ((tq.trans hb).trans N.param) pair
  exact (not_le_of_gt hp.2.2.2) (h r (hr.trans tq) hn' x' y' hx hp.1 hy hp.2.1 hp.2.2.1)

end GuessingAt
end
end Cotorsion.Colorings.BooleanNames
