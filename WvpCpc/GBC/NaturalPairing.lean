import WvpCpc.GBC.NaturalSemiring
import WvpCpc.GBC.ClassSeparation
import WvpCpc.GBC.WilsonCardinal

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem gap {a b : N.Element} (less : r a.1 b.1) : ∃ k : N.Element, b = (a+k)+1 := by
  let φ : SetFormula 0 := .imp (.mem (.var 1) (.var 0)) (.mem (.var 0) (.var 2))
  let p (x : M) := h.successor (N.plus a.1 x)
  have cp : h.ClassMap p := (N.plus_class (h.classMap_const a.1) h.classMap_id).comp h h.classMap_successor
  let S := h.classImage cp N.set
  let w : Fin 3 → M → M := ![id,fun _ => a.1,fun _ => S]
  have cl : {x | r a.1 x → r x S} ∈ classes := by
    have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
    simpa [φ,w,SetFormula.interpret,SetTerm.interpret] using c
  have succ (x : M) (hx : r x N.set) (ih : r a.1 x → r x S) (ax : r a.1 (h.successor x)) : r (h.successor x) S := by
    rcases (h.mem_successor x a.1).1 ax with eq|lt
    · exact (h.mem_classImage cp _ _).2 ⟨_,N.zero,by rw [← eq]; exact congrArg h.successor (N.plus_zero a.2)⟩
    · obtain ⟨y,hy,ey⟩ := (h.mem_classImage cp _ _).1 (ih lt)
      exact (h.mem_classImage cp _ _).2 ⟨_,N.succ hy,by change h.successor (N.plus a.1 (h.successor y))=h.successor x; rw [N.plus_succ a.2 hy]; exact congrArg h.successor ey⟩
  obtain ⟨k,hk,eq⟩ := (h.mem_classImage cp _ _).1 (N.induction_class cl (fun e => (h.not_mem_empty _ e).elim) succ _ b.2 less)
  refine ⟨⟨k,hk⟩,Subtype.ext ?_⟩
  change b.1=N.plus (N.plus a.1 k) (h.successor h.emptySet)
  rw [N.plus_succ (N.plus_mem a.2 hk) N.zero,N.plus_zero (N.plus_mem a.2 hk)]
  exact eq.symm

theorem add_one_ne_zero (x : N.Element) : x+1≠0 := by
  intro eq
  have e := congrArg Subtype.val eq
  change N.plus x.1 (h.successor h.emptySet) = h.emptySet at e
  rw [N.plus_succ x.2 N.zero,N.plus_zero x.2] at e
  exact h.not_mem_empty x.1 (e ▸ (h.mem_successor _ _).2 (Or.inl rfl))

private def code (x y : N.Element) := (x+y)*(x+y)+x

private theorem code_ne {a b c d : N.Element} (lt : r (a+b).1 (c+d).1) : code N a b≠code N c d := by
  obtain ⟨k,eq⟩ := N.gap lt
  intro same
  let s := a+b
  let t := b + s + s*k + s*k + k*k + k + k + c
  have exp : code N c d=code N a b+(t+1) := by
    unfold code
    rw [eq]
    dsimp [s,t]
    ring
  have e : (t+1)=0 := add_left_cancel (exp.symm.trans (same.symm.trans (add_zero _).symm))
  exact N.add_one_ne_zero t e

private theorem pair_inj (a b c d : N.Element) (eq : code N a b=code N c d) : a=c ∧ b=d := by
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal (a+b).2) (Model.ordinal_mem N.ordinal (c+d).2) with lt|same|gt
  · exact (N.code_ne lt eq).elim
  · have sum : a+b=c+d := Subtype.ext same
    unfold code at eq
    rw [sum] at eq
    obtain rfl : a=c := add_left_cancel eq
    exact ⟨rfl,add_left_cancel sum⟩
  · exact (N.code_ne gt eq.symm).elim

def pair (p : M) :=
  let s := N.plus (h.first p) (h.second p)
  N.plus (N.times s s) (h.first p)

theorem pair_class : h.ClassMap N.pair :=
  let c := N.plus_class h.classMap_first h.classMap_second
  N.plus_class (N.times_class c c) h.classMap_first

private theorem pair_mk (a b : N.Element) : N.pair (h.opair a.1 b.1)=(code N a b).1 := by simp [pair,code]; rfl

theorem pair_mem {p : M} (hp : r p (h.product N.set N.set)) : r (N.pair p) N.set := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h.mem_product.1 hp
  exact N.pair_mk ⟨a,ha⟩ ⟨b,hb⟩ ▸ (code N ⟨a,ha⟩ ⟨b,hb⟩).2

theorem pair_injective {p q : M} (hp : r p (h.product N.set N.set)) (hq : r q (h.product N.set N.set)) (e : N.pair p=N.pair q) : p=q := by
  obtain ⟨a,ha,b,hb,rfl⟩ := h.mem_product.1 hp
  obtain ⟨c,hc,d,hd,rfl⟩ := h.mem_product.1 hq
  rw [N.pair_mk ⟨a,ha⟩ ⟨b,hb⟩,N.pair_mk ⟨c,hc⟩ ⟨d,hd⟩] at e
  obtain ⟨ae,be⟩ := N.pair_inj _ _ _ _ (Subtype.ext e)
  exact congrArg₂ h.opair (congrArg Subtype.val ae) (congrArg Subtype.val be)

theorem product_injection : ∃ f, Injection h (h.product N.set N.set) N.set f := by
  obtain ⟨_,f,ff,ev,_⟩ := N.pair_class.onSet h (h.product N.set N.set)
  exact ⟨f,h.IsFunction_of_values ff (fun p hp => ev p hp ▸ N.pair_mem hp),
    fun p hp q hq e => N.pair_injective hp hq ((ev p hp).symm.trans (e.trans (ev q hq)))⟩

end
end Cotorsion.GBC.Wilson.NaturalNumbers
