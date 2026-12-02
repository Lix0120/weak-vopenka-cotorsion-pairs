import WvpCpc.GBC.WilsonSeedCollapse
import WvpCpc.GBC.WilsonRankSequence
import WvpCpc.GBC.WilsonStages

namespace Cotorsion.GBC.Wilson
open FilterOn InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Filters in the model preserve conjunctions over each finite ordinal of the model. -/
theorem FilterOn.large_all_finite {I U n : M} (u : FilterOn h I U) (N : NaturalNumbers h) (hn : r n N.set)
    {P : Set M} (cp : P ∈ classes) (hp : ∀ i, r i n → Large r U (fun a => h.opair i a ∈ P)) :
    Large r U (fun a => ∀ i, r i n → h.opair i a ∈ P) := by
  let S := {z | ∀ i, r i (h.first z) → r i n → h.opair i (h.second z) ∈ P}
  let v := Expr.var (A := ℕ)
  let p : SetFormula 1 := .allIn 3 (v 0) (.imp (.mem (v 3) (v 2)) (.pred 0 (.pair (v 3) (v 1))))
  have cls := h.formula_class p (K := fun _ => P) (fun _ => cp) ![h.first,h.second,fun _ => n]
    (fun i => by fin_cases i <;> first | exact h.classMap_first | exact h.classMap_second | exact h.classMap_const n)
  have cs : S ∈ classes := by simpa [p,v,S,SetFormula.interpret,SetFormula.allIn,SetTerm.interpret,Function.update] using cls
  have cl := u.large_class cs
  have m : ∀ j, r j N.set → Large r U (fun a => ∀ i, r i j → r i n → h.opair i a ∈ P) := by
    apply N.induction_class (P := {j | Large r U (fun a => ∀ i, r i j → r i n → h.opair i a ∈ P)}) (by simpa [S] using cl)
    · exact u.large_of_forall (fun _ _ i hi => (h.not_mem_empty _ hi).elim)
    · intro j _ ih
      change Large r U (fun a => ∀ i, r i j → r i n → h.opair i a ∈ P) at ih
      by_cases jn : r j n
      · exact u.large_mono (u.large_and (hp j jn) ih) (fun _ _ p i hi ix =>
          ((h.mem_successor _ _).1 hi).elim (fun e => e ▸ p.1) (fun ij => p.2 i ij ix))
      · exact u.large_mono ih (fun _ _ p i hi ix =>
          ((h.mem_successor _ _).1 hi).elim (fun e => (jn (e ▸ ix)).elim) (fun ij => p i ij ix))
  exact u.large_mono (m n hn) (fun _ _ p i hi => p i hi hi)

theorem RankData.rank_level (V : RankData h) {a : M} (oa : OrdinalIn r a) : V.rank (V.level a) = a := by
  apply h.extensional
  intro k
  constructor
  · intro m
    obtain ⟨z,hz,lt|rfl⟩ := (V.rank_spec _ _).1 m
    · exact oa.1 _ ((V.mem_level oa).1 hz) _ lt
    · exact (V.mem_level oa).1 hz
  · intro ka
    have e := V.rank_ordinal (Model.ordinal_mem oa ka)
    exact e ▸ V.rank_mem ((V.mem_level oa).2 (e.symm ▸ ka))

namespace AssignmentFilter
variable {N : NaturalNumbers h} {X Y C D f U : M} {H : PowerHom h N X Y C D f} (u : AssignmentFilter H U)
include u

theorem restriction_of_fixed_coordinates (xy : SubsetOf r Y X) (coord : ∀ y, r y Y → Large r U (fun a => h.value a y = y)) :
    f = N.restriction X Y := by
  obtain ⟨_,func,_⟩ := h.table_function (f := fun z => h.interSet (h.second z) (h.first z))
    (h.classMap_interSet h.classMap_second h.classMap_first) (N.words Y) (h.powerSet (N.words X))
  apply h.function_ext H.func (f := f) (g := N.restriction X Y)
    (h.IsFunction_of_values func (fun A ha => (h.mem_powerSet _ _).2 (fun w hw =>
      (h.mem_interSet.1 (N.restriction_value ((h.mem_powerSet _ _).1 ha) ▸ hw)).2)))
  intro A ha
  have sub := (h.mem_powerSet _ _).1 ha
  rw [N.restriction_value sub]
  apply h.extensional
  intro w
  rw [h.mem_interSet]
  by_cases wy : r w (N.words Y)
  · obtain ⟨n,hn,fw⟩ := N.mem_words.1 wy
    let P := {z | h.value (h.second z) (h.value w (h.first z)) = h.value w (h.first z)}
    have cw := Model.ClassMap.apply h (h.classMap_const w) h.classMap_first
    have cp : P ∈ classes := (Model.ClassMap.apply h h.classMap_second cw).equalizer h cw
    have orig (i : M) (hi : r i n) : Large r U (fun a => h.opair i a ∈ P) := by
      simpa [P] using coord _ (h.value_mem fw hi)
    have agree := u.ultra.large_all_finite N hn cp orig
    have fixed := u.ultra.large_mono agree (Q := fun a => h.compose w a = w) (fun a ha e => by
      apply h.function_ext (h.compose_function fw (h.mem_functions.1 ha)) (h.IsFunction_of_values fw (fun j hj => xy _ (h.value_mem fw hj)))
      intro j hj
      exact (h.compose_value fw hj).trans (by simpa [P] using e j hj))
    rw [u.eval_words hn fw sub]
    exact ⟨fun l => (by obtain ⟨a,_,m,e⟩ := u.ultra.exists_large (u.ultra.large_and l fixed); exact ⟨e ▸ m,wy⟩),
      fun hw => u.ultra.large_mono fixed (fun _ _ e => e.symm ▸ hw.1)⟩
  · have z := (h.mem_powerSet _ _).1 (h.value_mem H.func ha)
    exact iff_of_false (fun m => wy (z _ m)) (fun m => wy m.2)

omit u in
/-- A pointed homomorphism different from restriction moves a member of its target stage. -/
theorem moved_in_stage (R : RankData h) {a b V : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b)
    {N : NaturalNumbers h} {C D f U : M} {H : PowerHom h N (R.level b) (R.level a) C D f}
    (u : AssignmentFilter H U) (xv : SubsetOf r (R.level b) V) (yv : SubsetOf r (R.level a) V)
    (nontrivial : ∀ _ : r a b ∨ a = b, f ≠ N.restriction (R.level b) (R.level a))
    (c j : M)
    (diag : ∀ z, r z V → h.value j z = h.value c (Term.termClass h (h.functions (R.level a) (R.level b)) U (Term.termSet N (R.level b) (R.level a) V)
      (Term.const (h := h) (h.functions (R.level a) (R.level b)) z)))
    (seeds : ∀ y, r y (R.level a) → h.value c (Term.seed N (R.level b) (R.level a) V U y) = y)
    (injective : ∀ x, r x (Term.quotient h (h.functions (R.level a) (R.level b)) U (Term.termSet N (R.level b) (R.level a) V)) →
      ∀ y, r y (Term.quotient h (h.functions (R.level a) (R.level b)) U (Term.termSet N (R.level b) (R.level a) V)) →
        h.value c x = h.value c y → x = y)
    (contains : SubsetOf r (R.level a) (h.value j (R.level b))) :
    ∃ x, r x (R.level a) ∧ h.value j x ≠ x := by
  by_contra! fixed
  have ab : r a b ∨ a = b := by
    rcases h.ordinal_trichotomy oa ob with ab | e | ba
    · exact Or.inl ab
    · exact Or.inr e
    · have xy := (R.mem_level oa).2 ((R.rank_level ob).symm ▸ ba)
      exact (h.mem_irrefl _ (fixed _ xy ▸ contains _ xy)).elim
  apply nontrivial ab
  apply u.restriction_of_fixed_coordinates (R.level_mono ob ab)
  intro y hy
  have sy := (Term.mem_termSet N).2 (Term.seedTerm_mem N hy xv)
  have cy := (Term.mem_termSet N).2 (Term.const_term N (X := R.level b) (Y := R.level a) (yv _ hy))
  have eq := (seeds y hy).trans ((fixed _ hy).symm.trans (diag y (yv _ hy)))
  have same := injective _ (Term.seed_mem_quotient hy xv) _ ((Term.mem_quotient h).2 ⟨_,cy,rfl⟩) eq
  exact u.ultra.large_mono ((Term.class_eq h u.ultra.toFilterOn sy cy).1 same) (fun a ha e =>
    by simpa only [Term.seedTerm_value ha,Term.const_value ha] using e)

end AssignmentFilter
end
end Cotorsion.GBC.Wilson
