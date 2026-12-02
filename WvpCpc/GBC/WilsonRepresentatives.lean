import WvpCpc.GBC.WilsonCardinal

namespace Cotorsion.GBC.Wilson.ModelOps
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

theorem partial_inverse {k : M → M} (ck : h.ClassMap k) (A : M) :
    ∃ g : M → M, h.ClassMap g ∧ ∀ y, (∃ x, r x A ∧ k x = y) → r (g y) A ∧ k (g y) = y := by
  let C := {p | r (h.second p) A ∧ k (h.second p) = h.first p}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const A)) ((h.classMap_second.comp h ck).equalizer h h.classMap_first)
  have rel (x y : M) : Rel r C y x ↔ r x A ∧ k x = y := by simp [h.rel_iff,C]
  obtain ⟨g,cg,eg⟩ := h.choiceMap cc
  exact ⟨g,cg,fun y hy => (rel _ _).1 (eg y (by obtain ⟨x,e⟩ := hy; exact ⟨x,(rel _ _).2 e⟩))⟩

theorem left_inverse {k : M → M} (ck : h.ClassMap k) {A : M} (nonempty : ∃ a, r a A)
    (inj : ∀ x, r x A → ∀ y, r y A → k x = k y → x = y) :
    ∃ g : M → M, h.ClassMap g ∧ (∀ z, r (g z) A) ∧ ∀ x, r x A → g (k x) = x := by
  classical
  obtain ⟨p,cp,ep⟩ := partial_inverse h ck A
  obtain ⟨a,ha⟩ := nonempty
  let C := {z | r (p z) A}
  let g (z : M) := if _ : z ∈ C then p z else a
  have cg : h.ClassMap g := Model.ClassMap.ite h (cp.membership h (h.classMap_const A)) cp (h.classMap_const a)
  refine ⟨g,cg,fun z => ?_,fun x hx => ?_⟩
  · by_cases hz : z ∈ C
    · simpa only [g,dif_pos hz] using hz
    · simpa only [g,dif_neg hz] using ha
  · have e := ep (k x) ⟨x,hx,rfl⟩
    simpa only [g,dif_pos (show k x ∈ C from e.1)] using inj _ e.1 x hx e.2

/-- Distinct representatives for a family of injections of A into A indexed by a subset of A. -/
theorem representatives {A D code : M} (cd : Injection h D A code) (ne : ∃ x, r x D)
    {e : M → M} (ce : h.ClassMap e)
    (maps : ∀ d, r d D → ∀ a, r a A → r (e (h.opair d a)) A)
    (inj : ∀ d, r d D → ∀ a, r a A → ∀ b, r b A → e (h.opair d a) = e (h.opair d b) → a = b) :
    ∃ t, Injection h D A t ∧ ∀ d, r d D → ∃ a, r a A ∧ h.value t d = e (h.opair d a) := by
  classical
  obtain ⟨κ,η,ok,onto,min⟩ := initial_ordinal h D
  let C := {p | ∃ w, r w A ∧ h.second p = e (h.opair (h.value η (h.domain (h.first p))) w) ∧ ¬r (h.second p) (h.range (h.first p))}
  have cc : C ∈ classes := by
    let v := Expr.var (A:=ℕ)
    let φ : SetFormula 1 := .exIn 10 (v 0) (.conj (.pred 0 (.pair (.pair (v 1) (v 10)) (v 2))) ((SetFormula.mem (v 2) (v 3)).imp .falsum))
    let a : Fin 4 → M → M := ![fun _ => A,fun p => h.value η (h.domain (h.first p)),h.second,h.range ∘ h.first]
    have c := h.formula_class φ (K:=fun _ => h.classGraph e) (fun _ => ce) a (fun i => by fin_cases i <;> first | exact h.classMap_const _ | exact (h.classMap_const η).apply h (h.classMap_first.comp h h.classMap_domain) | exact h.classMap_second | exact h.classMap_first.comp h h.classMap_range)
    have rel (z y : M) : h.opair z y ∈ h.classGraph e ↔ y = e z := (h.rel_iff _).symm.trans h.rel_classGraph
    simpa [C,φ,a,v,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,rel] using c
  have m (s z : M) : Rel r C s z ↔ ∃ w, r w A ∧ z = e (h.opair (h.value η (h.domain s)) w) ∧ ¬r z (h.range s) := by simp [h.rel_iff,C]
  obtain ⟨step,cs,pick⟩ := h.choiceMap cc
  obtain ⟨f,cf,rec⟩ := ordinal_recursion h cs
  have fresh (i : M) (ik : r i κ) : (∃ w, r w A ∧ f i = e (h.opair (h.value η i) w)) ∧ ∀ j, r j i → f i ≠ f j := by
    let d := h.value η i
    have hd := h.value_mem onto.func ik
    obtain ⟨s,B,fs,ev,eqn⟩ := rec i (Model.ordinal_mem ok ik)
    have dom := h.domain_of_function fs
    have fresh' : ∃ w, r w A ∧ ¬r (e (h.opair d w)) (h.range s) := by
      by_contra! all
      let k (x : M) := e (h.opair d (h.value code x))
      have ck : h.ClassMap k := ((h.classMap_const d).pair h ((h.classMap_const code).apply h h.classMap_id)).comp h ce
      obtain ⟨g,cg,gD,eg⟩ := left_inverse h ck ne (fun x hx y hy eqn => cd.inj x hx y hy (inj d hd _ (h.value_mem cd.func hx) _ (h.value_mem cd.func hy) eqn))
      obtain ⟨_,t,ft,et,_⟩ := (((h.classMap_const s).apply h h.classMap_id).comp h cg).onSet h i
      refine min i ik t ⟨h.IsFunction_of_values ft (fun j hj => et _ hj ▸ gD _),?_⟩
      intro x hx
      obtain ⟨j,mj⟩ := h.mem_range.1 (all (h.value code x) (h.value_mem cd.func hx))
      obtain ⟨j',z,ji,_,m'⟩ := fs.1 _ (h.graphEntry_iff.1 mj)
      obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 m')
      exact ⟨j,ji,(et _ ji).trans ((congrArg g (h.value_eq_of_entry fs ji mj)).trans (eg _ hx))⟩
    obtain ⟨w,wa,ws⟩ := fresh'
    have can : Rel r C s (e (h.opair d w)) := (m s _).2 ⟨w,wa,by rw [dom],ws⟩
    obtain ⟨v,va,ve,sv⟩ := (m s _).1 (pick s ⟨_,can⟩)
    rw [dom] at ve
    refine ⟨⟨v,va,eqn.trans ve⟩,fun j ji c => sv (h.mem_range.2 ⟨j,?_⟩)⟩
    have ez := (ev j ji).trans (c.symm.trans eqn)
    exact ez ▸ h.entry_value fs ji
  have distinct (i : M) (hi : r i κ) (j : M) (hj : r j κ) (hij : f i = f j) : i = j := by
    rcases h.ordinal_trichotomy (Model.ordinal_mem ok hi) (Model.ordinal_mem ok hj) with lt | s | gt
    · exact ((fresh j hj).2 _ lt hij.symm).elim
    · exact s
    · exact ((fresh i hi).2 _ gt hij).elim
  obtain ⟨g,cg,eg⟩ := partial_inverse h ((h.classMap_const η).apply h h.classMap_id) κ
  have gd (d : M) (hd : r d D) := eg d (onto.onto d hd)
  obtain ⟨_,t,ft,et,_⟩ := (cg.comp h cf).onSet h D
  have chosen (d : M) (hd : r d D) : ∃ w, r w A ∧ h.value t d = e (h.opair d w) := by
    obtain ⟨w,hw,ew⟩ := (fresh _ (gd _ hd).1).1
    have ed : h.value η (g d) = d := (gd _ hd).2
    rw [ed] at ew
    exact ⟨w,hw,(et _ hd).trans ew⟩
  refine ⟨t,⟨h.IsFunction_of_values ft (fun d hd => ?_),?_⟩,chosen⟩
  · obtain ⟨w,hw,eqn⟩ := chosen d hd
    exact eqn ▸ maps d hd w hw
  · intro x hx y hy eqn
    have e := distinct _ (gd _ hx).1 _ (gd _ hy).1 (((et _ hx).symm.trans eqn).trans (et _ hy))
    exact (gd _ hx).2.symm.trans ((congrArg (h.value η) e).trans (gd _ hy).2)

end Cotorsion.GBC.Wilson.ModelOps
