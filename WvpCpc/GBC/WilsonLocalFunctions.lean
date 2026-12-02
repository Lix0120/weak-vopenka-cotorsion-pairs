import WvpCpc.GBC.WilsonCritical

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace BoundedFormula

private def pairLaw (x y p : ℕ) : BoundedFormula := .conj (.mem x p) (.conj (.mem y p) (.allIn 29 p (.disj (.eq 29 x) (.eq 29 y))))
private def orderedLaw (x y p : ℕ) : BoundedFormula := .exIn 25 p (.exIn 26 p (.conj (pairLaw x x 25) (.conj (pairLaw x y 26) (pairLaw 25 26 p))))

private theorem pair_iff {x y z : M} : (r x z ∧ r y z ∧ ∀ i, r i z → i=x ∨ i=y) ↔ PairSet r x y z := by
  constructor
  · rintro ⟨mx,my,all⟩ a
    exact ⟨all a,fun eqn => eqn.elim (fun e => e ▸ mx) (fun e => e ▸ my)⟩
  · exact fun pp => ⟨(pp x).2 (Or.inl rfl),(pp y).2 (Or.inr rfl),fun i => (pp i).1⟩

def funcLaw (A B f : ℕ) : BoundedFormula := .conj
  (.allIn 20 f (.exIn 21 A (.exIn 22 B (orderedLaw 21 22 20))))
  (.allIn 20 A (.exIn 21 B (.conj (.entry f 20 21) (.allIn 22 B ((entry f 20 22).imp (.eq 22 21))))))

include h in
private theorem bounded_func (A B f : M) {v : ℕ → M} (vA : v 0 = A) (vB : v 1 = B) (vf : v 2 = f) :
    (funcLaw 0 1 2).holds r v ↔ IsFunction r A B f := by
  simp only [funcLaw,orderedLaw,pairLaw,holds,Function.update,reduceCtorEq,↓reduceDIte,vA,vB,vf]
  change ((∀ p, r p f → ∃ a, r a A ∧ ∃ b, r b B ∧ ∃ s, r s p ∧ ∃ t, r t p ∧
    (r a s ∧ r a s ∧ ∀ i, r i s → i = a ∨ i = a) ∧ (r a t ∧ r b t ∧ ∀ i, r i t → i = a ∨ i = b) ∧
    (r s p ∧ r t p ∧ ∀ i, r i p → i = s ∨ i = t)) ∧
    (∀ a, r a A → ∃ b, r b B ∧ GraphEntry r f a b ∧ ∀ c, r c B → GraphEntry r f a c → c = b)) ↔ _
  simp only [pair_iff]
  constructor
  · rintro ⟨typed,ev⟩
    have typ : ∀ p, r p f → ∃ a b, r a A ∧ r b B ∧ OrderedPair r a b p := by
      intro z hz
      obtain ⟨a,ha,b,hb,s,_,t,_,sa,tb,st⟩ := typed z hz
      exact ⟨a,b,ha,hb,s,t,sa,tb,st⟩
    refine ⟨typ,fun a ha => ?_⟩
    obtain ⟨b,_,fb,uni⟩ := ev a ha
    refine ⟨b,fb,fun c fc => uni c ?_ fc⟩
    obtain ⟨p,fp,pp⟩ := fc
    obtain ⟨x,y,_,hy,xy⟩ := typ _ fp
    exact (h.opair_inj ((h.ordered_iff.1 pp).symm.trans (h.ordered_iff.1 xy))).2 ▸ hy
  · intro fs
    refine ⟨fun p hp => ?_,fun a ha => ?_⟩
    · obtain ⟨a,b,ha,hb,s,t,sa,tb,st⟩ := fs.1 _ hp
      exact ⟨a,ha,b,hb,s,(st s).2 (Or.inl rfl),t,(st t).2 (Or.inr rfl),sa,tb,st⟩
    · exact ⟨_,h.value_mem fs ha,h.entry_value fs ha,fun b _ eb => (h.value_eq_of_entry fs ha eb).symm⟩

end BoundedFormula

namespace LocalEmbedding
variable {U W j : M} (J : LocalEmbedding h U W j)
include J

theorem map_function {A B f : M} (a : r A U) (b : r B U) (t : r f U) (fs : IsFunction r A B f) :
    IsFunction r (h.value j A) (h.value j B) (h.value j f) := by
  let v := ![A,B,f]
  let σ (i : ℕ) := Fin.ofNat' 3 i
  have H := J.bounded (BoundedFormula.funcLaw 0 1 2) σ v (fun i => by fin_cases i <;> assumption)
  exact (BoundedFormula.bounded_func _ _ _ (h:=h) (v:=h.value j ∘ v ∘ σ) rfl rfl rfl).1
    (H.1 ((BoundedFormula.bounded_func _ _ _ (h:=h) (v:=v ∘ σ) rfl rfl rfl).2 fs))

theorem map_value {A B f x : M} (a : r A U) (b : r B U) (t : r f U) (fs : IsFunction r A B f) (hx : r x A) :
    h.value (h.value j f) (h.value j x) = h.value j (h.value f x) := by
  have xu := J.source _ a _ hx
  exact h.value_eq_of_entry (J.map_function a b t fs) ((J.mem xu a).1 hx)
    ((J.entry t xu (J.source _ b _ (h.value_mem fs hx))).1 (h.entry_value fs hx))

theorem map_injective {a b : M} (au : r a U) (bu : r b U) (e : h.value j a = h.value j b) : a = b :=
  (J.bounded (.eq 0 1) (fun i => Fin.ofNat' 2 i) ![a,b] (fun i => by fin_cases i <;> assumption)).2 e

theorem map_power {A : M} (au : r A U) (pu : r (h.powerSet A) U) (full : SubsetOf r (h.powerSet (h.value j A)) W) :
    h.value j (h.powerSet A) = h.powerSet (h.value j A) := by
  let φ : Elementary 0 2 := .all ((Elementary.mem 0 2).iff (.subsetOf 0 1))
  let v : Fin 2 → Members U r := ![⟨A,au⟩,⟨h.powerSet A,pu⟩]
  have H := J.elementary φ v
  have sub {T : M} (tr : TransitiveSet r T) (x y : Members T r) : SubsetOf (memberRel T r) x y ↔ SubsetOf r x.val y.val :=
    ⟨fun e z zx => e ⟨z,tr _ x.prop z zx⟩ zx,fun e z => e z.val⟩
  have ground : φ.realize (memberRel U r) Fin.elim0 v := by
    intro x
    rw [Elementary.realize_iff,Elementary.realize_subsetOf]
    exact (h.mem_powerSet _ _).trans (sub J.source x (v 0)).symm
  have target := H.1 ground
  have entry (x : M) (xw : r x W) : r x (h.value j (h.powerSet A)) ↔ SubsetOf r x (h.value j A) := by
    have e := target ⟨x,xw⟩
    rw [Elementary.realize_iff,Elementary.realize_subsetOf] at e
    exact e.trans (sub J.target ⟨x,xw⟩ ⟨_,h.value_mem J.func au⟩)
  apply h.extensional
  intro x
  exact ⟨fun m => (h.mem_powerSet _ _).2 ((entry x (J.target _ (h.value_mem J.func pu) _ m)).1 m),
    fun m => (entry x (full x m)).2 ((h.mem_powerSet _ _).1 m)⟩

theorem image_functions {A B : M} (au : r A U) (bu : r B U) (fu : r (h.functions A B) U)
    {t : M} (tw : r t W) : r t (h.value j (h.functions A B)) ↔ IsFunction r (h.value j A) (h.value j B) t := by
  let σ (i : ℕ) : Fin 4 := match i with | 0 => 1 | 1 => 2 | _ => 0
  let χ : Elementary 0 4 := (BoundedFormula.funcLaw 0 1 2).compile σ
  let φ : Elementary 0 3 := .all ((Elementary.mem 0 3).iff χ)
  have local_iff {T : M} (tr : TransitiveSet r T) (a b c e : Members T r) :
      χ.realize (memberRel T r) Fin.elim0 (Fin.cons e ![a,b,c]) ↔ IsFunction r a.val b.val e.val := by
    let v : Fin 4 → Members T r := Fin.cons e ![a,b,c]
    exact (((BoundedFormula.funcLaw 0 1 2).realize_compile σ v).trans
      (BoundedFormula.absolute tr _ (v ∘ σ))).trans
      (BoundedFormula.bounded_func _ _ _ (h:=h) (v:=Subtype.val ∘ v ∘ σ) rfl rfl rfl)
  let a : Members U r := ⟨A,au⟩
  let b : Members U r := ⟨B,bu⟩
  let c : Members U r := ⟨h.functions A B,fu⟩
  have ground : φ.realize (memberRel U r) Fin.elim0 ![a,b,c] := by
    intro g
    rw [Elementary.realize_iff]
    exact h.mem_functions.trans (local_iff J.source a b c g).symm
  have targ := (J.elementary φ ![a,b,c]).1 ground ⟨t,tw⟩
  rw [Elementary.realize_iff] at targ
  let m (x : Members U r) : Members W r := ⟨h.value j x.val,h.value_mem J.func x.prop⟩
  have ea : (fun i => m (![a,b,c] i)) = ![m a,m b,m c] := by funext i; fin_cases i <;> rfl
  change r t (h.value j (h.functions A B)) ↔ χ.realize (memberRel W r) Fin.elim0 (Fin.cons ⟨t,tw⟩ (fun i => m (![a,b,c] i))) at targ
  rw [ea] at targ
  exact targ.trans (local_iff J.target (m a) (m b) (m c) ⟨t,tw⟩)

end LocalEmbedding
end Cotorsion.GBC.Wilson
