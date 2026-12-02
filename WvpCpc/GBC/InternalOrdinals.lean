import WvpCpc.GBC.Hierarchy

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
namespace Model
variable (h : Model r classes)
noncomputable section

def emptySet : M := h.empty.choose
@[simp] theorem not_mem_empty (z : M) : ¬ r z h.emptySet := h.empty.choose_spec z

def insertSet (x a : M) : M := h.unionSet (h.upair (h.upair x x) a)
@[simp] theorem mem_insertSet (x a z : M) : r z (h.insertSet x a) ↔ z = x ∨ r z a := by
  rw [insertSet,h.mem_unionSet]
  constructor
  · rintro ⟨w,hw,hz⟩
    rcases h.mem_upair.1 hw with rfl | rfl
    · exact Or.inl (or_self_iff.1 (h.mem_upair.1 hz))
    · exact Or.inr hz
  · rintro (rfl | ha)
    · exact ⟨_,h.mem_upair.2 (Or.inl rfl),h.mem_upair.2 (Or.inl rfl)⟩
    · exact ⟨_,h.mem_upair.2 (Or.inr rfl),ha⟩

def successor (a : M) := h.insertSet a a
@[simp] theorem mem_successor (a z : M) : r z (h.successor a) ↔ z = a ∨ r z a := h.mem_insertSet _ _ _

include h in
theorem mem_irrefl (x : M) : ¬ r x x := by
  intro hx
  obtain ⟨y,hy,hn⟩ := h.foundation (h.upair x x) ⟨x,h.mem_upair.2 (Or.inl rfl)⟩
  obtain rfl := or_self_iff.1 (h.mem_upair.1 hy)
  exact hn _ hx hy

theorem empty_ordinal : OrdinalIn r h.emptySet := ⟨fun y hy => (h.not_mem_empty y hy).elim,fun y hy => (h.not_mem_empty y hy).elim⟩

theorem successor_ordinal {a : M} (ha : OrdinalIn r a) : OrdinalIn r (h.successor a) := by
  constructor
  · intro y hy z hz
    apply (h.mem_successor _ _).2
    rcases (h.mem_successor _ _).1 hy with rfl | hy
    · exact Or.inr hz
    · exact Or.inr (ha.1 y hy z hz)
  · intro y hy
    rcases (h.mem_successor _ _).1 hy with rfl | hy
    · exact ha.1
    · exact ha.2 y hy

include h in
theorem ordinal_trichotomy {x y : M} (hx : OrdinalIn r x) (hy : OrdinalIn r y) : r x y ∨ x = y ∨ r y x := by
  classical
  by_contra bad
  let U := h.successor x
  let V := h.successor y
  let nc (a b : M) := ¬ (r a b ∨ a = b ∨ r b a)
  let noncomp {n : ℕ} (a b : Fin n) : Elementary 0 n := ((Elementary.mem a b).disj ((Elementary.eq a b).disj (Elementary.mem b a))).neg
  have he {n : ℕ} (a b : Fin n) (env : Fin n → M) : (noncomp a b).realize r Fin.elim0 env ↔ nc (env a) (env b) := by simp [noncomp,nc,Elementary.realize]
  let φ : Elementary 0 2 := Elementary.ex ((Elementary.mem 0 (Fin.succ (Fin.succ 0))).conj (noncomp 1 0))
  obtain ⟨A,hA⟩ := h.separate φ Fin.elim0 (fun i => Fin.elim0 i) ![V] U
  have hA' (a : M) : r a A ↔ r a U ∧ ∃ b, r b V ∧ nc a b := by
    simpa only [φ,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize,he,Fin.cons_zero,Fin.cons_succ,Matrix.cons_val_zero] using hA a
  obtain ⟨a,ha,amin⟩ := h.foundation A ⟨x,(hA' _).2 ⟨(h.mem_successor _ _).2 (Or.inl rfl),y,(h.mem_successor _ _).2 (Or.inl rfl),bad⟩⟩
  obtain ⟨haU,b,hbV,hb⟩ := (hA' _).1 ha
  obtain ⟨B,hB⟩ := h.separate (noncomp (n:=2) 1 0) Fin.elim0 (fun i => Fin.elim0 i) ![a] V
  have hB' (t : M) : r t B ↔ r t V ∧ nc a t := by simpa only [he,Fin.cons_one,Fin.cons_zero,Matrix.cons_val_zero] using hB t
  obtain ⟨t,ht,tmin⟩ := h.foundation B ⟨b,(hB' _).2 ⟨hbV,hb⟩⟩
  obtain ⟨htV,hat⟩ := (hB' _).1 ht
  apply hat
  right; left
  apply h.extensional
  intro z
  constructor
  · intro hza
    have hzU := (h.successor_ordinal hx).1 _ haU z hza
    have cmp : ¬ nc z t := fun n => amin z hza ((hA' _).2 ⟨hzU,t,htV,n⟩)
    rcases (not_not.1 cmp : r z t ∨ z = t ∨ r t z) with H | H | H
    · exact H
    · exact (hat (Or.inr (Or.inr (H ▸ hza)))).elim
    · exact (hat (Or.inr (Or.inr ((ordinal_mem (h.successor_ordinal hx) haU).1 z hza t H)))).elim
  · intro hzt
    have hzV := (h.successor_ordinal hy).1 _ htV z hzt
    have cmp : ¬ nc a z := fun n => tmin z hzt ((hB' _).2 ⟨hzV,n⟩)
    rcases (not_not.1 cmp : r a z ∨ a = z ∨ r z a) with H | H | H
    · exact (hat (Or.inl ((ordinal_mem (h.successor_ordinal hy) htV).1 z hzt a H))).elim
    · exact (hat (Or.inl (H ▸ hzt))).elim
    · exact H

include h in
theorem ordinal_subset {x y : M} (hx : OrdinalIn r x) (hy : OrdinalIn r y) : SubsetOf r x y ↔ r x y ∨ x = y := by
  constructor
  · intro hs
    rcases h.ordinal_trichotomy hx hy with hm | eq | hm
    · exact Or.inl hm
    · exact Or.inr eq
    · exact (h.mem_irrefl _ (hs _ hm)).elim
  · rintro (hm | rfl)
    · exact hy.1 x hm
    · exact fun _ h => h

theorem union_ordinal {a : M} (ha : ∀ b, r b a → OrdinalIn r b) : OrdinalIn r (h.unionSet a) := by
  constructor
  · intro x hx y hy
    obtain ⟨b,hb,hm⟩ := (h.mem_unionSet _ _).1 hx
    exact (h.mem_unionSet _ _).2 ⟨b,hb,(ha _ hb).1 _ hm _ hy⟩
  · intro x hx
    obtain ⟨b,hb,hm⟩ := (h.mem_unionSet _ _).1 hx
    exact (ha _ hb).2 _ hm

end
end Model
end Cotorsion.GBC
