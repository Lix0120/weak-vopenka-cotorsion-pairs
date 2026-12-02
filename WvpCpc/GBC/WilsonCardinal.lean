import WvpCpc.GBC.WilsonNaturalRecursion
import WvpCpc.GBC.Zorn

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

structure Surjection (h : Model r classes) (A B f : M) : Prop where
  func : IsFunction r A B f
  onto : ∀ y, r y B → ∃ x, r x A ∧ h.value f x = y

structure Injection (h : Model r classes) (A B f : M) : Prop where
  func : IsFunction r A B f
  inj : ∀ x, r x A → ∀ y, r y A → h.value f x = h.value f y → x = y

namespace ModelOps
variable (h)

theorem ordinal_recursion {step : M → M} (cs : h.ClassMap step) :
    ∃ f : M → M, h.ClassMap f ∧ ∀ a, OrdinalIn r a →
      ∃ s B, IsFunction r a B s ∧ (∀ i, r i a → h.value s i = f i) ∧ f a = step s := by
  obtain ⟨G,cG,idx,rec⟩ := cs.recursion h
  let f := h.classValue G
  have gr (a : M) (oa : OrdinalIn r a) : Rel r G a (f a) := h.classValue_rel (rec a oa).1.exists
  have cf : h.ClassMap f := h.classMap_classValue cG (fun a y z ey ez => by
    obtain ⟨p,pg,ep⟩ := ey
    obtain ⟨b,t,ob,bt⟩ := idx p pg
    have e := (h.opair_inj ((h.ordered_iff.1 ep).symm.trans (h.ordered_iff.1 bt))).1
    exact (rec a (e ▸ ob)).1.unique ⟨p,pg,ep⟩ ez)
  refine ⟨f,cf,fun a oa => ?_⟩
  obtain ⟨_,s,hs,ev⟩ := rec a oa
  have entry (i : M) (ia : r i a) : GraphEntry r s i (f i) := (h.initial_entry hs _ _).2 ⟨gr i (Model.ordinal_mem oa ia),ia⟩
  have val (i : M) (ia : r i a) := h.initial_value hs ia (gr i (Model.ordinal_mem oa ia)) (rec i (Model.ordinal_mem oa ia)).1
  let B := h.range s
  have fs : IsFunction r a B s := h.function_of_entries (fun z hz => ((hs z).1 hz).2) (fun i hi =>
    ⟨f i,entry i hi,fun y ey => (rec i (Model.ordinal_mem oa hi)).1.unique ((h.initial_entry hs i y).1 ey).1 (gr _ (Model.ordinal_mem oa hi))⟩)
    (fun i hi => h.mem_range.2 ⟨i,val i hi ▸ entry i hi⟩)
  exact ⟨s,B,fs,val,(ev _).1 (gr a oa)⟩

theorem surjection_class {A B f : M → M} (a : h.ClassMap A) (b : h.ClassMap B) (c : h.ClassMap f) :
    {x | Surjection h (A x) (B x) (f x)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let p : SetFormula 0 := .conj (AlgebraFormula.function.call [v 0,v 1,v 2])
    (.allIn 3 (v 1) (.exIn 4 (v 0) (.eq (.app (v 2) (v 4)) (v 3))))
  let w : Fin 3 → M → M := ![A,B,f]
  have cls := h.formula_class p (K:=Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> assumption)
  convert cls using 1
  ext x
  simp only [p,v,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,Function.update,GraphFormula.interpret_function,Set.mem_setOf_eq]
  exact ⟨fun g => ⟨g.func,g.onto⟩,fun ⟨fs,onto⟩ => ⟨fs,onto⟩⟩

theorem enumeration_exists (A : M) : ∃ a f, OrdinalIn r a ∧ Surjection h a A f := by
  classical
  by_cases ne : ∃ x, r x A
  · obtain ⟨x,hx⟩ := ne
    let S := {p | r (h.second p) A ∧ ¬r (h.second p) (h.range (h.first p))}
    have cS : S ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const A))
      (h.class_neg (h.classMap_second.membership h (h.classMap_first.comp h h.classMap_range)))
    have rel (s y : M) : Rel r S s y ↔ r y A ∧ ¬r y (h.range s) := by simp [h.rel_iff,S]
    obtain ⟨g,cg,eg⟩ := h.choiceMap cS
    obtain ⟨f,cf,rec⟩ := ordinal_recursion h cg
    by_contra! no
    have fresh {a : M} (oa : OrdinalIn r a) : r (f a) A ∧ ∀ i, r i a → f a ≠ f i := by
      obtain ⟨s,B,fs,ev,step⟩ := rec a oa
      have missing : ∃ y, r y A ∧ ¬r y (h.range s) := by
        by_contra! all
        let C := {i | r (h.value s i) A}
        have cC : C ∈ classes := ((h.classMap_const s).apply h h.classMap_id).membership h (h.classMap_const A)
        have ct := Model.ClassMap.ite h cC ((h.classMap_const s).apply h h.classMap_id) (h.classMap_const x)
        obtain ⟨_,t,ft,et,_⟩ := ct.onSet h a
        refine no a t oa ⟨h.IsFunction_of_values ft (fun i hi => ?_),?_⟩
        · rw [et _ hi]
          split_ifs with H
          · exact H
          · exact hx
        · intro y ya
          obtain ⟨i,ey⟩ := h.mem_range.1 (all y ya)
          obtain ⟨j,z,ja,_,m⟩ := fs.1 _ (h.graphEntry_iff.1 ey)
          obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 m)
          have e := h.value_eq_of_entry fs ja ey
          have ic : i ∈ C := show r (h.value s i) A from e ▸ ya
          exact ⟨i,ja,(et _ ja).trans ((dif_pos ic).trans e)⟩
      have fresh := (rel _ _).1 (eg s (by obtain ⟨y,hy⟩ := missing; exact ⟨y,(rel _ _).2 hy⟩))
      refine step ▸ ⟨fresh.1,fun i hi eqn => fresh.2 (h.mem_range.2 ⟨i,?_⟩)⟩
      have e := (ev i hi).trans eqn.symm
      exact e ▸ h.entry_value fs hi
    have inj (a : M) (oa : OrdinalIn r a) (b : M) (ob : OrdinalIn r b) (e : f a = f b) : a = b := by
      rcases h.ordinal_trichotomy oa ob with lt | eqn | gt
      · exact ((fresh ob).2 _ lt e.symm).elim
      · exact eqn
      · exact ((fresh oa).2 _ gt e).elim
    obtain ⟨a,oa,na⟩ := h.exists_ordinal_outside cf inj A
    exact na (fresh oa).1
  · exact ⟨h.emptySet,h.emptySet,h.empty_ordinal,⟨⟨fun z hz => (h.not_mem_empty _ hz).elim,fun z hz => (h.not_mem_empty _ hz).elim⟩,fun y hy => (ne ⟨y,hy⟩).elim⟩⟩

/-- The least ordinal α with a surjection α → A. -/
theorem initial_ordinal (A : M) : ∃ a f, OrdinalIn r a ∧ Surjection h a A f ∧ ∀ i, r i a → ∀ g, ¬Surjection h i A g := by
  let C := {p | Surjection h (h.first p) A (h.second p)}
  have cc : C ∈ classes := surjection_class h h.classMap_first (h.classMap_const A) h.classMap_second
  let p : Elementary 1 1 := .ex (.relation 0 1 0)
  have cls := h.comprehension p (fun _ => C) (fun _ => cc) Fin.elim0
  have m (z : M) : z ∈ p.classOf r (fun _ => C) Fin.elim0 ↔ ∃ g, Surjection h z A g := by simp [p,Elementary.classOf,Elementary.realize_ex,Elementary.realize_relation,h.rel_iff,C]
  obtain ⟨a,f,oa,fa⟩ := enumeration_exists h A
  obtain ⟨a,oa,aa,min⟩ := h.first_ordinal cls ⟨a,oa,(m a).2 ⟨f,fa⟩⟩
  obtain ⟨g,ga⟩ := (m a).1 aa
  exact ⟨a,g,oa,ga,fun i hi t st => min i hi ((m i).2 ⟨t,st⟩)⟩

end ModelOps
end Cotorsion.GBC.Wilson
