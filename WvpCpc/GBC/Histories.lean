import WvpCpc.GBC.RecursionFormula
import Mathlib.Data.Fin.VecNotation

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
namespace Model
variable (h : Model r classes)

theorem ordinal_mem {a i : M} (ha : OrdinalIn r a) (hi : r i a) : OrdinalIn r i :=
  ⟨ha.2 i hi,fun j hj => ha.2 j (ha.1 i hi j hj)⟩

theorem inDomain_opair {a i y : M} : InDomain r a (h.opair i y) ↔ r i a := by
  constructor
  · rintro ⟨j,hj,t,e⟩
    exact (h.opair_inj (h.ordered_iff.1 e)).1.symm ▸ hj
  · exact fun hi => ⟨i,hi,y,h.is_opair _ _⟩

include h in
theorem restriction_exists (s i : M) : ∃ t, Restricts r s i t := by
  let p : Elementary 0 2 := Elementary.inDomain 1 0
  simpa only [Restricts,p,Elementary.realize_inDomain,Fin.cons_one,Fin.cons_zero,Matrix.cons_val_zero]
    using h.separate p (fun e => Fin.elim0 e) (fun e => Fin.elim0 e) ![i] s

include h in
theorem restriction_entry {s i t : M} (ht : Restricts r s i t) (j y : M) :
    GraphEntry r t j y ↔ GraphEntry r s j y ∧ r j i := by
  rw [h.graphEntry_iff,h.graphEntry_iff,ht _,h.inDomain_opair]

include h in
theorem restriction_history {F : Set M} {a s i t : M} (ha : OrdinalIn r a) (hs : History r F a s)
    (hi : r i a) (ht : Restricts r s i t) : History r F i t := by
  refine ⟨fun p hp => ((ht p).1 hp).2,?_,?_⟩
  · intro j hj
    obtain ⟨y,hy,hu⟩ := hs.2.1 j (ha.1 i hi j hj)
    exact ⟨y,(h.restriction_entry ht j y).2 ⟨hy,hj⟩,fun z hz => hu _ ((h.restriction_entry ht j z).1 hz).1⟩
  · intro j hj y hy
    obtain ⟨w,hw,hf⟩ := hs.2.2 j (ha.1 i hi j hj) y ((h.restriction_entry ht j y).1 hy).1
    refine ⟨w,fun p => ?_,hf⟩
    rw [hw,ht]
    refine ⟨fun ⟨hp,hd⟩ => ⟨⟨hp,?_⟩,hd⟩,fun ⟨⟨hp,_⟩,hd⟩ => ⟨hp,hd⟩⟩
    obtain ⟨k,hk,b,e⟩ := hd
    exact ⟨k,ha.2 i hi j hj k hk,b,e⟩

include h in
theorem history_ext {F : Set M} {a s t : M} (hs : History r F a s) (ht : History r F a t)
    (he : ∀ i, r i a → ∀ x y, GraphEntry r s i x → GraphEntry r t i y → x = y) : s = t := by
  apply h.extensional
  intro z
  constructor
  · intro hz
    obtain ⟨i,hi,y,hy⟩ := hs.1 z hz
    obtain ⟨b,hb,_⟩ := ht.2.1 _ hi
    obtain rfl := he _ hi _ _ ⟨z,hz,hy⟩ hb
    exact h.ordered_iff.1 hy ▸ h.graphEntry_iff.1 hb
  · intro hz
    obtain ⟨i,hi,y,hy⟩ := ht.1 z hz
    obtain ⟨b,hb,_⟩ := hs.2.1 _ hi
    obtain rfl := he _ hi _ _ hb ⟨z,hz,hy⟩
    exact h.ordered_iff.1 hy ▸ h.graphEntry_iff.1 hb

include h in
theorem history_unique {F : Set M} (func : ∀ s x y, Rel r F s x → Rel r F s y → x = y)
    {a s t : M} (ha : OrdinalIn r a) (hs : History r F a s) (ht : History r F a t) : s = t := by
  let p : Elementary 0 3 := Elementary.disagree 1 (Fin.succ (Fin.succ 0)) 0
  obtain ⟨d,hd⟩ := h.separate p (fun e => Fin.elim0 e) (fun e => Fin.elim0 e) ![s,t] a
  have hd' (i : M) : r i d ↔ r i a ∧ ∃ x y, GraphEntry r s i x ∧ GraphEntry r t i y ∧ x ≠ y := by
    simpa [p] using hd i
  apply h.history_ext hs ht
  intro i hi x y hx hy
  by_contra hn
  obtain ⟨j,hj,hmin⟩ := h.foundation d ⟨i,(hd' i).2 ⟨hi,x,y,hx,hy,hn⟩⟩
  obtain ⟨hja,b,c,hb,hc,ne⟩ := (hd' j).1 hj
  obtain ⟨u,hu,hfu⟩ := hs.2.2 _ hja _ hb
  obtain ⟨v,hv,hfv⟩ := ht.2.2 _ hja _ hc
  have he := h.history_ext (h.restriction_history ha hs hja hu) (h.restriction_history ha ht hja hv) (by
    intro k hk d₁ d₂ h₁ h₂
    by_contra neq
    exact hmin k hk ((hd' k).2 ⟨ha.1 j hja k hk,d₁,d₂,((h.restriction_entry hu k d₁).1 h₁).1,
      ((h.restriction_entry hv k d₂).1 h₂).1,neq⟩))
  exact ne (func u b c hfu (he ▸ hfv))

end Model
end Cotorsion.GBC
