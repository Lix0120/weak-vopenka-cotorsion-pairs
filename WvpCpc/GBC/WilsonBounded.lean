import WvpCpc.GBC.WilsonRank

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop}
abbrev Members (U : M) (r : M → M → Prop) := {x // r x U}
abbrev memberRel (U : M) (r : M → M → Prop) (x y : Members U r) := r x.val y.val
variable {U : M}

theorem pair_absolute (tr : TransitiveSet r U) {x y z : Members U r} :
    PairSet (memberRel U r) x y z ↔ PairSet r x.val y.val z.val := by
  constructor
  · intro P a
    constructor
    · intro az
      exact ((P ⟨a,tr _ z.prop _ az⟩).1 az).elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e))
    · rintro (rfl|rfl)
      · exact (P x).2 (Or.inl rfl)
      · exact (P y).2 (Or.inr rfl)
  · intro P a
    simpa only [Subtype.ext_iff] using P a.val

theorem ordered_absolute (tr : TransitiveSet r U) {x y z : Members U r} :
    OrderedPair (memberRel U r) x y z ↔ OrderedPair r x.val y.val z.val := by
  constructor
  · rintro ⟨s,t,hs,ht,hz⟩
    exact ⟨s,t,(pair_absolute tr).1 hs,(pair_absolute tr).1 ht,(pair_absolute tr).1 hz⟩
  · rintro ⟨s,t,hs,ht,hz⟩
    let a : Members U r := ⟨s,tr _ z.prop _ ((hz _).2 (Or.inl rfl))⟩
    let b : Members U r := ⟨t,tr _ z.prop _ ((hz _).2 (Or.inr rfl))⟩
    exact ⟨a,b,(pair_absolute tr).2 hs,(pair_absolute tr).2 ht,(pair_absolute tr).2 hz⟩

theorem entry_absolute (tr : TransitiveSet r U) {f x y : Members U r} :
    GraphEntry (memberRel U r) f x y ↔ GraphEntry r f.val x.val y.val := by
  constructor
  · rintro ⟨p,pf,hp⟩; exact ⟨p,pf,(ordered_absolute tr).1 hp⟩
  · rintro ⟨p,pf,hp⟩; exact ⟨⟨p,tr _ f.prop _ pf⟩,pf,(ordered_absolute tr).2 hp⟩

theorem transitive_absolute (tr : TransitiveSet r U) {x : Members U r} : TransitiveSet (memberRel U r) x ↔ TransitiveSet r x.val := by
  constructor
  · intro H y hy z hz
    let t : Members U r := ⟨y,tr _ x.prop _ hy⟩
    exact H t hy ⟨z,tr _ t.prop _ hz⟩ hz
  · exact fun H y hy z hz => H y hy z hz

theorem ordinal_absolute (tr : TransitiveSet r U) {x : Members U r} : OrdinalIn (memberRel U r) x ↔ OrdinalIn r x.val := by
  constructor
  · exact fun H => ⟨(transitive_absolute tr).1 H.1,fun y hy => (transitive_absolute tr).1 (H.2 ⟨y,tr _ x.prop _ hy⟩ hy)⟩
  · exact fun H => ⟨(transitive_absolute tr).2 H.1,fun y hy => (transitive_absolute tr).2 (H.2 y hy)⟩

/-- Bounded set formulas with ordered-pair graph entries and ordinal predicates. -/
inductive BoundedFormula
  | eq (a b : ℕ)
  | mem (a b : ℕ)
  | entry (f a b : ℕ)
  | ordinal (a : ℕ)
  | falsum
  | conj (p q : BoundedFormula)
  | disj (p q : BoundedFormula)
  | imp (p q : BoundedFormula)
  | allIn (i a : ℕ) (p : BoundedFormula)
  | exIn (i a : ℕ) (p : BoundedFormula)
namespace BoundedFormula

def holds (r : M → M → Prop) : BoundedFormula → (ℕ → M) → Prop
  | .eq a b,v => v a = v b
  | .mem a b,v => r (v a) (v b)
  | .entry f a b,v => GraphEntry r (v f) (v a) (v b)
  | .ordinal a,v => OrdinalIn r (v a)
  | .falsum,_ => False
  | .conj p q,v => p.holds r v ∧ q.holds r v
  | .disj p q,v => p.holds r v ∨ q.holds r v
  | .imp p q,v => p.holds r v → q.holds r v
  | .allIn i a p,v => ∀ x, r x (v a) → p.holds r (Function.update v i x)
  | .exIn i a p,v => ∃ x, r x (v a) ∧ p.holds r (Function.update v i x)

def compile : BoundedFormula → {n : ℕ} → (ℕ → Fin n) → Elementary 0 n
  | .eq a b,_,ρ => .eq (ρ a) (ρ b)
  | .mem a b,_,ρ => .mem (ρ a) (ρ b)
  | .entry f a b,_,ρ => .entry (ρ f) (ρ a) (ρ b)
  | .ordinal a,_,ρ => .ordinal (ρ a)
  | .falsum,_,_ => .falsum
  | .conj p q,_,ρ => (p.compile ρ).conj (q.compile ρ)
  | .disj p q,_,ρ => (p.compile ρ).disj (q.compile ρ)
  | .imp p q,_,ρ => (p.compile ρ).imp (q.compile ρ)
  | .allIn i a p,_,ρ => .all ((Elementary.mem 0 (ρ a).succ).imp (p.compile (Function.update (Fin.succ ∘ ρ) i 0)))
  | .exIn i a p,_,ρ => .ex ((Elementary.mem 0 (ρ a).succ).conj (p.compile (Function.update (Fin.succ ∘ ρ) i 0)))

private theorem extEnv {n : ℕ} (v : Fin n → M) (ρ : ℕ → Fin n) (i : ℕ) (x : M) :
    Fin.cons x v ∘ Function.update (Fin.succ ∘ ρ) i 0 = Function.update (v ∘ ρ) i x := by
  funext j
  by_cases e : j = i
  · subst j; simp [Function.comp_apply]
  · simp [e,Function.comp_apply,Function.update_of_ne]

theorem realize_compile {n : ℕ} (p : BoundedFormula) (ρ : ℕ → Fin n) (v : Fin n → M) :
    (p.compile ρ).realize r Fin.elim0 v ↔ p.holds r (v ∘ ρ) := by
  induction p generalizing n with
  | eq | mem | falsum => rfl
  | entry => exact Elementary.realize_entry .. 
  | ordinal => exact Elementary.realize_ordinal ..
  | conj p q hp hq => simp [compile,holds,hp,hq]
  | disj p q hp hq => simp [compile,holds,hp,hq]
  | imp p q hp hq => exact imp_congr (hp _ _) (hq _ _)
  | allIn i a p ih => simp [compile,holds,Elementary.realize,ih,extEnv]
  | exIn i a p ih => simp [compile,holds,Elementary.realize,ih,extEnv]

theorem absolute (tr : TransitiveSet r U) (p : BoundedFormula) (v : ℕ → Members U r) :
    p.holds (memberRel U r) v ↔ p.holds r (Subtype.val ∘ v) := by
  induction p generalizing v with
  | eq => exact Subtype.ext_iff
  | mem | falsum => rfl
  | entry => exact entry_absolute tr
  | ordinal => exact ordinal_absolute tr
  | conj p q hp hq => exact and_congr (hp v) (hq v)
  | disj p q hp hq => exact or_congr (hp v) (hq v)
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | allIn i a p ih =>
    constructor
    · intro H x hx
      let y : Members U r := ⟨x,tr _ (v a).prop _ hx⟩
      simpa only [Function.comp_update] using (ih _).1 (H y hx)
    · intro H y hy
      apply (ih _).2
      rw [Function.comp_update]
      exact H y hy
  | exIn i a p ih =>
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨y,hy,by simpa only [Function.comp_update] using (ih _).1 he⟩
    · rintro ⟨x,hx,he⟩
      let y : Members U r := ⟨x,tr _ (v a).prop _ hx⟩
      exact ⟨y,hx,(ih _).2 (by rwa [Function.comp_update])⟩
end BoundedFormula

/-- An elementary embedding between two transitive sets of the model, with a set graph. -/
structure LocalEmbedding {classes : Set (Set M)} (h : Model r classes) (U W f : M) : Prop where
  source : TransitiveSet r U
  target : TransitiveSet r W
  func : IsFunction r U W f
  elementary : ∀ {n} (p : Elementary 0 n) (v : Fin n → Members U r),
    p.realize (memberRel U r) Fin.elim0 v ↔ p.realize (memberRel W r) Fin.elim0
      (fun i => ⟨h.value f (v i),h.value_mem func (v i).prop⟩)

namespace LocalEmbedding
variable {classes : Set (Set M)} {h : Model r classes} {U W f : M} (j : LocalEmbedding h U W f)

include j in
theorem bounded {n : ℕ} (p : BoundedFormula) (ρ : ℕ → Fin n) (v : Fin n → M) (hv : ∀ i, r (v i) U) :
    p.holds r (v ∘ ρ) ↔ p.holds r (h.value f ∘ v ∘ ρ) := by
  let s : Fin n → Members U r := fun i => ⟨v i,hv i⟩
  let t : Fin n → Members W r := fun i => ⟨h.value f (v i),h.value_mem j.func (hv i)⟩
  exact (p.absolute j.source (s ∘ ρ)).symm.trans ((p.realize_compile ρ s).symm.trans
    ((j.elementary (p.compile ρ) s).trans ((p.realize_compile ρ t).trans (p.absolute j.target (t ∘ ρ)))))

end LocalEmbedding
end Cotorsion.GBC.Wilson
