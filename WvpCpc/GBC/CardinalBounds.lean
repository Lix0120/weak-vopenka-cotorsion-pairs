import WvpCpc.GBC.CardinalSquare

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def CardLE (h : Model r classes) (X Y : M) : Prop := ∃ f, Injection h X Y f

namespace CardLE

theorem of_classMap {X Y : M} {f : M → M} (cf : h.ClassMap f)
    (mem : ∀ x, r x X → r (f x) Y) (inj : ∀ x, r x X → ∀ y, r y X → f x=f y → x=y) : CardLE h X Y := by
  obtain ⟨_,g,fg,val,_⟩ := cf.onSet h X
  exact ⟨g,h.IsFunction_of_values fg (fun x hx => val _ hx ▸ mem x hx),fun x hx y hy e =>
    inj x hx y hy (((val _ hx).symm.trans e).trans (val _ hy))⟩

theorem trans {X Y Z : M} (i : CardLE h X Y) (j : CardLE h Y Z) : CardLE h X Z := by
  obtain ⟨_,a⟩ := i
  obtain ⟨_,b⟩ := j
  exact ⟨_,a.then_inj b⟩

theorem of_subset {X Y : M} (sub : SubsetOf r X Y) : CardLE h X Y := ⟨_,ModelOps.inclusion_injection h sub⟩

theorem prod {X Y Z W : M} (i : CardLE h X Y) (j : CardLE h Z W) : CardLE h (h.product X Z) (h.product Y W) := by
  obtain ⟨_,a⟩ := i
  obtain ⟨_,b⟩ := j
  exact a.prod_map b

theorem definable {X Y : M → M} (ca : h.ClassMap X) (cb : h.ClassMap Y) :
    {z | CardLE h (X z) (Y z)} ∈ classes := by
  let C := {p | Injection h (X (h.first p)) (Y (h.first p)) (h.second p)}
  have cc : C ∈ classes := ModelOps.injection_class h (h.classMap_first.comp h ca) (h.classMap_first.comp h cb) h.classMap_second
  let φ : SetFormula 1 := .ex 1 (.pred 0 (.pair (.var 0) (.var 1)))
  have cl := h.formula_class φ (K:=fun _ => C) (fun _ => cc) ![id] (fun i => by fin_cases i; exact h.classMap_id)
  simpa [CardLE,C,φ,SetFormula.interpret,SetTerm.interpret,Function.update] using cl

theorem image_le {X : M} {f : M → M} (cf : h.ClassMap f) : CardLE h (h.classImage cf X) X := by
  obtain ⟨v,cv,ev⟩ := ModelOps.partial_inverse h cf X
  have has {x : M} (hx : r x (h.classImage cf X)) := ev x ((h.mem_classImage cf _ _).1 hx)
  exact of_classMap cv (fun x hx => (has hx).1) (fun x hx y hy eq => (has hx).2.symm.trans ((congrArg f eq).trans (has hy).2))

theorem singleton (N : NaturalNumbers h) {κ : M} (inf : SubsetOf r N.set κ) (x : M) :
    CardLE h (h.upair x x) κ := of_classMap (h.classMap_const h.emptySet) (fun _ _ => inf _ N.zero)
      (fun _ ha _ hb _ => (or_self_iff.1 (h.mem_upair.1 ha)).trans (or_self_iff.1 (h.mem_upair.1 hb)).symm)

theorem union_pair (N : NaturalNumbers h) {κ A B : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (i : CardLE h A κ) (j : CardLE h B κ) : CardLE h (h.unionPair A B) κ := by
  classical
  obtain ⟨f,fi⟩ := i
  obtain ⟨g,gi⟩ := j
  let z := h.emptySet
  let u := h.successor z
  have apart : u≠z := h.successor_ne_empty _
  let code (x : M) := if r x A then h.opair z (h.value f x) else h.opair u (h.value g x)
  have cf := (h.classMap_const z).pair h ((h.classMap_const f).apply h h.classMap_id)
  have cg := (h.classMap_const u).pair h ((h.classMap_const g).apply h h.classMap_id)
  have cc : h.ClassMap code := Model.ClassMap.ite h (h.classMap_id.membership h (h.classMap_const A)) cf cg
  apply CardLE.trans (Y:=h.product κ κ) _ (ModelOps.square_injection h N ok inf)
  apply of_classMap cc
  · intro x hx
    by_cases xa : r x A
    · simp only [code,if_pos xa]; exact h.pair_mem_product.2 ⟨inf _ N.zero,h.value_mem fi.func xa⟩
    · simp only [code,if_neg xa]; exact h.pair_mem_product.2 ⟨inf _ (N.succ N.zero),h.value_mem gi.func ((h.mem_unionPair.1 hx).resolve_left xa)⟩
  · intro x hx y hy eq
    by_cases xa : r x A <;> by_cases ya : r y A <;> simp only [code,xa,ya,if_true,if_false] at eq
    · exact fi.inj _ xa _ ya (h.opair_inj eq).2
    · exact (apart (h.opair_inj eq).1.symm).elim
    · exact (apart (h.opair_inj eq).1).elim
    · exact gi.inj _ ((h.mem_unionPair.1 hx).resolve_left xa) _ ((h.mem_unionPair.1 hy).resolve_left ya) (h.opair_inj eq).2

theorem indexed_union (N : NaturalNumbers h) {κ I : M} {F : M → M} (cf : h.ClassMap F)
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (idx : CardLE h I κ)
    (bound : ∀ i, r i I → CardLE h (F i) κ) : CardLE h (h.unionSet (h.classImage cf I)) κ := by
  let U := h.unionSet (h.classImage cf I)
  let P := {p | r (h.second p) I ∧ r (h.first p) (F (h.second p))}
  have cP : P ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const I))
    (h.classMap_first.membership h (h.classMap_second.comp h cf))
  obtain ⟨i,ci,pick⟩ := h.choiceMap cP
  have rel (x y : M) : Rel r P x y ↔ r y I ∧ r x (F y) := by simp [P,h.rel_iff]
  have has {x : M} (hx : r x U) : r (i x) I ∧ r x (F (i x)) := by
    obtain ⟨s,hs,xs⟩ := (h.mem_unionSet _ _).1 hx
    obtain ⟨a,ha,rfl⟩ := (h.mem_classImage cf _ _).1 hs
    exact (rel _ _).1 (pick x ⟨a,(rel _ _).2 ⟨ha,xs⟩⟩)
  let Q := {p | Injection h (F (h.first p)) κ (h.second p)}
  have cQ : Q ∈ classes := ModelOps.injection_class h (h.classMap_first.comp h cf) (h.classMap_const _) h.classMap_second
  obtain ⟨g,cg,eg⟩ := h.choiceMap cQ
  have ri (a f : M) : Rel r Q a f ↔ Injection h (F a) κ f := by simp [Q,h.rel_iff]
  have inj {a : M} (ha : r a I) : Injection h (F a) κ (g a) := (ri _ _).1 (eg a (by obtain ⟨f,hf⟩ := bound a ha; exact ⟨f,(ri _ _).2 hf⟩))
  have code := ci.pair h ((ci.comp h cg).apply h h.classMap_id)
  have cu : CardLE h U (h.product I κ) := by
    apply of_classMap code
    · intro x hx
      exact h.pair_mem_product.2 ⟨(has hx).1,h.value_mem (inj (has hx).1).func (has hx).2⟩
    · intro x hx y hy eq
      obtain ⟨ab,uv⟩ := h.opair_inj eq
      change i x=i y at ab
      change h.value (g (i x)) x=h.value (g (i y)) y at uv
      rw [← ab] at uv
      exact (inj (has hx).1).inj x (has hx).2 y (ab.symm ▸ (has hy).2) uv
  exact (cu.trans (idx.prod (of_subset (fun _ hi => hi)))).trans (ModelOps.square_injection h N ok inf)

end CardLE
end
end Cotorsion.GBC.Wilson
