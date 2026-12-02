import WvpCpc.GBC.FreeCoefficients
import WvpCpc.GBC.WilsonJonsson
import WvpCpc.GBC.WilsonWordExtension

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Injection

theorem then_inj {A B C f g : M} (i : Injection h A B f) (j : Injection h B C g) :
    Injection h A C (h.compose f g) := by
  refine ⟨h.compose_function i.func j.func,fun x hx y hy e => ?_⟩
  rw [h.compose_value i.func hx,h.compose_value i.func hy] at e
  exact i.inj x hx y hy (j.inj _ (h.value_mem i.func hx) _ (h.value_mem i.func hy) e)

private theorem swap_class [DecidableEq M] (a b : M) : h.ClassMap (Equiv.swap a b) := by
  classical
  let C := {x : M | x = a}
  let D := {x : M | x = b}
  have cC : C ∈ classes := h.classMap_id.equalizer h (h.classMap_const a)
  have cD : D ∈ classes := h.classMap_id.equalizer h (h.classMap_const b)
  simpa only [C,D,Set.mem_setOf_eq,Equiv.swap_apply_def,id_eq] using
    Model.ClassMap.ite h cC (h.classMap_const b) (Model.ClassMap.ite h cD (h.classMap_const a) h.classMap_id)

theorem into_pred_of_omitted {a b y f : M} (i : Injection h a (h.successor b) f)
    (hy : r y (h.successor b)) (miss : ∀ x, r x a → h.value f x ≠ y) :
    ∃ g, Injection h a b g := by
  classical
  let σ := Equiv.swap b y
  have σy : σ y = b := Equiv.swap_apply_right _ _
  have mem (x : M) (hx : r x a) : r (σ (h.value f x)) b := by
    have avoid : σ (h.value f x) ≠ b := fun eq => miss x hx (σ.injective (eq.trans σy.symm))
    apply ((h.mem_successor b _).1 ?_).resolve_left avoid
    by_cases top : h.value f x = b
    · simpa only [top,σ,Equiv.swap_apply_left] using hy
    · simpa only [σ,Equiv.swap_apply_of_ne_of_ne top (miss x hx)] using h.value_mem i.func hx
  have cf := ((h.classMap_const f).apply h h.classMap_id).comp h (swap_class (h:=h) b y)
  obtain ⟨_,g,fg,ev,_⟩ := cf.onSet h a
  refine ⟨g,h.IsFunction_of_values fg (fun x hx => ev _ hx ▸ mem x hx),fun x hx z hz eq => ?_⟩
  exact i.inj x hx z hz (σ.injective (((ev _ hx).symm.trans eq).trans (ev _ hz)))

theorem cancel_succ {a b f : M} (i : Injection h (h.successor a) (h.successor b) f) :
    ∃ g, Injection h a b g := by
  have dom (x : M) (hx : r x a) := (h.mem_successor a x).2 (Or.inr hx)
  have last := (h.mem_successor a a).2 (Or.inl rfl)
  have j : Injection h a (h.successor b) (h.restrict f a) :=
    ⟨h.restrict_function (fun x hx => h.value_mem i.func (dom x hx)),fun x hx y hy eq =>
      i.inj x (dom x hx) y (dom y hy) (((h.restrict_value f hx).symm.trans eq).trans (h.restrict_value f hy))⟩
  refine j.into_pred_of_omitted (h.value_mem i.func last) (fun x hx eq => h.mem_irrefl a ?_)
  exact i.inj x (dom x hx) a last ((h.restrict_value f hx).symm.trans eq) ▸ hx

end Injection

namespace NaturalNumbers
variable (N : NaturalNumbers h)

theorem not_injection_succ {n : M} (hn : r n N.set) (f : M) : ¬ Injection h (h.successor n) n f := by
  let C := {p | Injection h (h.successor (h.first p)) (h.first p) (h.second p)}
  have cc : C ∈ classes := ModelOps.injection_class h (h.classMap_first.comp h h.classMap_successor) h.classMap_first h.classMap_second
  let φ : SetFormula 1 := (SetFormula.ex 1 (.pred 0 (.pair (.var 0) (.var 1)))).imp .falsum
  have cs := h.formula_class φ (K:=fun _ => C) (fun _ => cc) ![id] (fun i => by fin_cases i; exact h.classMap_id)
  have cP : {n | ∀ f, ¬ Injection h (h.successor n) n f} ∈ classes := by
    simpa [φ,C,SetFormula.interpret,SetTerm.interpret,Function.update] using cs
  refine N.induction_class cP (fun t i => ?_) (fun k _ ih t i => ?_) n hn f
  · exact h.not_mem_empty _ (h.value_mem i.func ((h.mem_successor _ _).2 (Or.inl rfl)))
  · obtain ⟨g,ig⟩ := i.cancel_succ
    exact ih g ig

theorem injection_self_onto {n f : M} (hn : r n N.set) (j : Injection h n n f) : Surjection h n n f := by
  classical
  refine ⟨j.func,fun y hy => ?_⟩
  by_contra missing
  obtain ⟨g,fg,pref,last⟩ := Word.snoc j.func hy
  apply N.not_injection_succ hn g
  refine ⟨fg,fun a ha b hb eq => ?_⟩
  rcases (h.mem_successor _ _).1 ha with rfl|ha
  · rcases (h.mem_successor _ _).1 hb with rfl|hb
    · rfl
    · exact (missing ⟨_,hb,(pref _ hb).symm.trans (eq.symm.trans last)⟩).elim
  · rcases (h.mem_successor _ _).1 hb with rfl|hb
    · exact (missing ⟨_,ha,(pref _ ha).symm.trans (eq.trans last)⟩).elim
    · exact j.inj _ ha _ hb (((pref _ ha).symm.trans eq).trans (pref _ hb))


theorem injection_onto_of_bounds {n X Y f a b : M} (hn : r n N.set)
    (lower : Injection h n X a) (upper : Injection h Y n b) (i : Injection h X Y f) :
    Surjection h X Y f := by
  have onto := N.injection_self_onto hn ((lower.then_inj i).then_inj upper)
  refine ⟨i.func,fun y hy => ?_⟩
  obtain ⟨z,hz,eq⟩ := onto.onto _ (h.value_mem upper.func hy)
  rw [h.compose_value (lower.then_inj i).func hz,h.compose_value lower.func hz] at eq
  exact ⟨_,h.value_mem lower.func hz,upper.inj _ (h.value_mem i.func (h.value_mem lower.func hz)) y hy eq⟩

theorem not_injection_of_lt {n m : M} (hn : r n N.set) (om : OrdinalIn r m) (nm : r n m) (f : M) :
    ¬ Injection h m n f := by
  intro i
  have sub (x : M) (hx : r x (h.successor n)) : r x m :=
    ((h.mem_successor _ _).1 hx).elim (fun e => e ▸ nm) (om.1 n nm x)
  apply N.not_injection_succ hn (h.restrict f (h.successor n))
  refine ⟨h.restrict_function (fun x hx => h.value_mem i.func (sub x hx)),fun x hx y hy eq => ?_⟩
  exact i.inj x (sub x hx) y (sub y hy) (((h.restrict_value f hx).symm.trans eq).trans (h.restrict_value f hy))

/-- The set X has internal finite cardinality n. -/
def HasSize (X n : M) : Prop := r n N.set ∧ ∃ f, Injection h n X f ∧ Surjection h n X f

end NaturalNumbers

theorem Surjection.section_injection {A B f : M} (s : Surjection h A B f) :
    ∃ g, Injection h B A g ∧ ∀ y, r y B → h.value f (h.value g y) = y := by
  obtain ⟨t,ct,back⟩ := ModelOps.partial_inverse h ((h.classMap_const f).apply h h.classMap_id) A
  obtain ⟨_,g,fg,val,_⟩ := ct.onSet h B
  have mem (y : M) (hy : r y B) : r (h.value g y) A := val _ hy ▸ (back y (s.onto y hy)).1
  have right (y : M) (hy : r y B) : h.value f (h.value g y)=y := val _ hy ▸ (back y (s.onto y hy)).2
  exact ⟨g,⟨h.IsFunction_of_values fg mem,fun x hx y hy e =>
    ((right _ hx).symm.trans (congrArg (h.value f) e)).trans (right _ hy)⟩,right⟩

namespace NaturalNumbers
variable (N : NaturalNumbers h)

theorem HasSize.unique {X n m : M} (a : N.HasSize X n) (b : N.HasSize X m) : n=m := by
  obtain ⟨hn,f,i,s⟩ := a
  obtain ⟨hm,g,j,t⟩ := b
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal hn) (Model.ordinal_mem N.ordinal hm) with lt|same|gt
  · obtain ⟨p,k,_⟩ := s.section_injection
    exact (N.not_injection_of_lt hn (Model.ordinal_mem N.ordinal hm) lt _ (j.then_inj k)).elim
  · exact same
  · obtain ⟨p,k,_⟩ := t.section_injection
    exact (N.not_injection_of_lt hm (Model.ordinal_mem N.ordinal hn) gt _ (i.then_inj k)).elim

theorem injection_onto_of_size {X Y n f : M} (a : N.HasSize X n) (b : N.HasSize Y n)
    (i : Injection h X Y f) : Surjection h X Y f := by
  obtain ⟨hn,_,lower,_⟩ := a
  obtain ⟨_,_,_,surj⟩ := b
  obtain ⟨_,upper,_⟩ := surj.section_injection
  exact N.injection_onto_of_bounds hn lower upper i

theorem hasSize_class {X n : M → M} (cX : h.ClassMap X) (cn : h.ClassMap n) :
    {z | N.HasSize (X z) (n z)} ∈ classes := by
  let C := {p | Injection h (n (h.first p)) (X (h.first p)) (h.second p) ∧
    Surjection h (n (h.first p)) (X (h.first p)) (h.second p)}
  have cC : C ∈ classes := h.class_conj
    (ModelOps.injection_class h (h.classMap_first.comp h cn) (h.classMap_first.comp h cX) h.classMap_second)
    (ModelOps.surjection_class h (h.classMap_first.comp h cn) (h.classMap_first.comp h cX) h.classMap_second)
  let φ : SetFormula 1 := .ex 1 (.pred 0 (.pair (.var 0) (.var 1)))
  have c := h.formula_class φ (K:=fun _ => C) (fun _ => cC) ![id] (fun i => by fin_cases i; exact h.classMap_id)
  apply h.class_conj (cn.membership h (h.classMap_const N.set))
  simpa only [φ,C,Set.mem_setOf_eq,SetFormula.interpret,SetTerm.interpret,Function.update,
    Matrix.cons_val_zero,Matrix.cons_val_fin_one,Fin.isValue,Fin.zero_eta,h.first_pair,h.second_pair] using c

private theorem finiteCard_exists : ∃ k : M → M, h.ClassMap k ∧
    ∀ X n, N.HasSize X n → k X=n := by
  let C := {p | N.HasSize (h.first p) (h.second p)}
  obtain ⟨k,ck,pick⟩ := h.choiceMap (N.hasSize_class h.classMap_first h.classMap_second)
  have rel (X n : M) : Rel r C X n ↔ N.HasSize X n := by simp [C,h.rel_iff]
  exact ⟨k,ck,fun X n hn => HasSize.unique N ((rel X _).1 (pick X ⟨n,(rel X n).2 hn⟩)) hn⟩

noncomputable def finiteCard : M → M := N.finiteCard_exists.choose

theorem finiteCard_class : h.ClassMap N.finiteCard := N.finiteCard_exists.choose_spec.1

theorem finiteCard_eq {X n : M} (a : N.HasSize X n) : N.finiteCard X=n := N.finiteCard_exists.choose_spec.2 X n a

theorem hasSize_finiteCard {X : M} (a : ∃ n, N.HasSize X n) : N.HasSize X (N.finiteCard X) := by
  obtain ⟨n,hn⟩ := a
  exact N.finiteCard_eq hn ▸ hn

theorem hasSize_of_bijection_to {X n f : M} (hn : r n N.set) (i : Injection h X n f)
    (s : Surjection h X n f) : N.HasSize X n := by
  obtain ⟨g,j,right⟩ := s.section_injection
  refine ⟨hn,g,j,j.func,fun x hx => ⟨_,h.value_mem i.func hx,?_⟩⟩
  exact i.inj _ (h.value_mem j.func (h.value_mem i.func hx)) _ hx (right _ (h.value_mem i.func hx))

theorem hasSize_of_injection {X n f : M} (hn : r n N.set) (i : Injection h X n f) :
    ∃ m, N.HasSize X m := by
  classical
  by_contra no
  let C := {p | Injection h X (h.first p) (h.second p)}
  have cC : C ∈ classes := ModelOps.injection_class h (h.classMap_const X) h.classMap_first h.classMap_second
  let φ : SetFormula 1 := (SetFormula.ex 1 (.pred 0 (.pair (.var 0) (.var 1)))).imp .falsum
  have cs := h.formula_class φ (K:=fun _ => C) (fun _ => cC) ![id] (fun i => by fin_cases i; exact h.classMap_id)
  have cP : {a | ∀ g, ¬ Injection h X a g} ∈ classes := by
    simpa [φ,C,SetFormula.interpret,SetTerm.interpret,Function.update] using cs
  apply N.induction_class cP (fun g j => ?_) (fun k hk ih g j => ?_) n hn f i
  · exact no ⟨_,N.hasSize_of_bijection_to N.zero j ⟨j.func,fun y hy => (h.not_mem_empty y hy).elim⟩⟩
  · by_cases onto : ∀ y, r y (h.successor k) → ∃ x, r x X ∧ h.value g x = y
    · exact no ⟨_,N.hasSize_of_bijection_to (N.succ hk) j ⟨j.func,onto⟩⟩
    · push_neg at onto
      obtain ⟨y,hy,miss⟩ := onto
      obtain ⟨v,jv⟩ := j.into_pred_of_omitted hy miss
      exact ih v jv

/-- Every subset of the range of an internal word has an internal finite cardinal. -/
theorem hasSize_of_subset_word {X I w : M} (hw : r w (N.words I)) (sub : SubsetOf r X (h.range w)) :
    N.HasSize X (N.finiteCard X) := by
  obtain ⟨n,hn,fw⟩ := N.mem_words.1 hw
  obtain ⟨t,ct,back⟩ := ModelOps.partial_inverse h ((h.classMap_const w).apply h h.classMap_id) n
  obtain ⟨_,g,fg,val,_⟩ := ct.onSet h X
  have pick (x : M) (hx : r x X) := back x ((InternalModule.FreeModule.word_range fw).1 (sub x hx))
  have j : Injection h X n g := ⟨h.IsFunction_of_values fg (fun x hx => val _ hx ▸ (pick x hx).1),
    fun x hx y hy eq => (pick x hx).2.symm.trans ((congrArg (h.value w)
      (((val _ hx).symm.trans eq).trans (val _ hy))).trans (pick y hy).2)⟩
  exact N.hasSize_finiteCard (N.hasSize_of_injection hn j)

theorem hasSize_le_of_injection {X Y n m f : M} (a : N.HasSize X n) (b : N.HasSize Y m)
    (i : Injection h X Y f) : r n m ∨ n=m := by
  obtain ⟨hn,_,lower,_⟩ := a
  obtain ⟨hm,_,_,surj⟩ := b
  obtain ⟨_,upper,_⟩ := surj.section_injection
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal hn) (Model.ordinal_mem N.ordinal hm) with lt|same|gt
  · exact Or.inl lt
  · exact Or.inr same
  · exact (N.not_injection_of_lt hm (Model.ordinal_mem N.ordinal hn) gt _ ((lower.then_inj i).then_inj upper)).elim

end NaturalNumbers
end Cotorsion.GBC.Wilson
