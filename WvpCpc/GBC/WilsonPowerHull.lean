import WvpCpc.GBC.WilsonJonsson
import WvpCpc.GBC.WilsonRelations

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)

structure PowerSequence (N : NaturalNumbers h) (D f : M) : Prop where
  func : ∃ B, IsFunction r N.set B f
  zero : h.value f h.emptySet = D
  succ : ∀ i, r i N.set → h.value f (h.successor i) = h.powerSet (h.value f i)

namespace PowerSequence

theorem uniform : ∃ s : M → M, h.ClassMap s ∧ ∀ D, PowerSequence N D (s D) := by
  let C := {p | PowerSequence N (h.first p) (h.second p)}
  let v := Expr.var (A:=ℕ)
  let P : SetFormula 2 := AlgebraFormula.conjunction [
    .ex 8 (AlgebraFormula.function.call [v 0,v 8,v 2]),.eq (.app (v 2) (v 1)) (v 3),
    .allIn 6 (v 0) (.ex 7 (.conj (.pred 0 (.pair (v 6) (v 7))) (.pred 1 (.pair (.app (v 2) (v 6)) (.app (v 2) (v 7))))))]
  let w : Fin 4 → M → M := ![fun _ => N.set,fun _ => h.emptySet,h.second,h.first]
  let K := ![h.classGraph h.successor,h.classGraph h.powerSet]
  have c := h.formula_class P (K:=K) (fun i => by fin_cases i <;> first | exact h.classMap_successor | exact power_class) w (fun i => by fin_cases i <;> first | exact h.classMap_const _ | exact h.classMap_second | exact h.classMap_first)
  have graph (f : M → M) (x y : M) : h.opair x y ∈ h.classGraph f ↔ y = f x := (h.rel_iff _).symm.trans h.rel_classGraph
  have cc : C ∈ classes := by
    convert c using 1
    ext x
    simp [P,K,w,v,SetFormula.interpret_call,SetFormula.allIn,AlgebraFormula.conjunction,SetFormula.interpret,SetTerm.interpret,Function.update,GraphFormula.interpret_function,graph,C]
    exact ⟨fun g => ⟨g.func,g.zero,g.succ⟩,fun ⟨fs,z,s⟩ => ⟨fs,z,s⟩⟩
  have rel (D f : M) : Rel r C D f ↔ PowerSequence N D f := by simp [h.rel_iff,C]
  obtain ⟨g,cg,eg⟩ := h.choiceMap cc
  refine ⟨g,cg,fun D => (rel _ _).1 (eg D ?_)⟩
  obtain ⟨B,f,fs,z,s⟩ := N.iteration power_class D
  exact ⟨f,(rel _ _).2 ⟨⟨B,fs⟩,z,s⟩⟩

noncomputable def hull (h : Model r classes) (f : M) := h.unionSet (h.range f)
variable {N} {D f : M} (s : PowerSequence N D f)

include s
theorem mem_hull {z : M} : r z (hull h f) ↔ ∃ i, r i N.set ∧ r z (h.value f i) := by
  obtain ⟨B,fs⟩ := s.func
  rw [hull,h.mem_unionSet]
  constructor
  · rintro ⟨w,wr,zw⟩
    obtain ⟨i,ei⟩ := h.mem_range.1 wr
    obtain ⟨j,y,hj,_,e⟩ := fs.1 _ (h.graphEntry_iff.1 ei)
    obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 e)
    exact ⟨i,hj,h.value_eq_of_entry fs hj ei ▸ zw⟩
  · exact fun ⟨i,hi,hz⟩ => ⟨_,h.mem_range.2 ⟨i,h.entry_value fs hi⟩,hz⟩

theorem transitive (tr : TransitiveSet r D) : ∀ i, r i N.set → TransitiveSet r (h.value f i) := by
  have cls := h.elementary_class (Elementary.transitive (k:=0) (n:=1) 0) (K:=Fin.elim0) (fun i => i.elim0)
    (fun _ => h.value f) (fun _ => (h.classMap_const f).apply h h.classMap_id)
  have c : {i | TransitiveSet r (h.value f i)} ∈ classes := by simpa using cls
  apply N.induction_class c (show TransitiveSet r (h.value f h.emptySet) from s.zero ▸ tr)
  intro i hi ti
  change TransitiveSet r (h.value f (h.successor i))
  rw [s.succ i hi]
  intro y hy z zy
  exact (h.mem_powerSet _ _).2 (fun w wz => ti z ((h.mem_powerSet _ _).1 hy _ zy) w wz)

private theorem increasing (tr : TransitiveSet r D) : ∀ j, r j N.set → ∀ i, r i j → SubsetOf r (h.value f i) (h.value f j) := by
  let v := Expr.var (A:=ℕ)
  let p : SetFormula 0 := .allIn 2 (v 0) (.allIn 3 (.app (v 1) (v 2)) (.mem (v 3) (.app (v 1) (v 0))))
  let w : Fin 2 → M → M := ![id,fun _ => f]
  have c := h.formula_class p (K:=Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
  have cls : {j | ∀ i, r i j → SubsetOf r (h.value f i) (h.value f j)} ∈ classes := c
  apply N.induction_class cls (fun i hi => (h.not_mem_empty i hi).elim)
  intro j hj ih i hi x hx
  rw [s.succ j hj]
  apply (h.mem_powerSet _ _).2
  apply s.transitive tr j hj _ _
  rcases (h.mem_successor _ _).1 hi with rfl | ij
  · exact hx
  · exact ih i ij x hx

theorem pair_mem (tr : TransitiveSet r D) {x y : M} (hx : r x (hull h f)) (hy : r y (hull h f)) : r (h.opair x y) (hull h f) := by
  obtain ⟨i,hi,xi⟩ := s.mem_hull.1 hx
  obtain ⟨j,hj,yj⟩ := s.mem_hull.1 hy
  have common : ∃ k, r k N.set ∧ r x (h.value f k) ∧ r y (h.value f k) := by
    rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal hi) (Model.ordinal_mem N.ordinal hj) with ij | e | ji
    · exact ⟨_,hj,s.increasing tr j hj i ij x xi,yj⟩
    · exact ⟨_,hj,e ▸ xi,yj⟩
    · exact ⟨_,hi,xi,s.increasing tr i hi j ji y yj⟩
  obtain ⟨k,hk,xk,yk⟩ := common
  refine s.mem_hull.2 ⟨_,N.succ (N.succ hk),?_⟩
  rw [s.succ _ (N.succ hk),s.succ k hk]
  apply (h.mem_powerSet _ _).2
  intro z hz
  apply (h.mem_powerSet _ _).2
  intro w hw
  rcases h.mem_upair.1 hz with rfl | rfl
  · exact (or_self_iff.1 (h.mem_upair.1 hw)) ▸ xk
  · exact (h.mem_upair.1 hw).elim (fun e => e ▸ xk) (fun e => e ▸ yk)

private noncomputable def slices (ω f A : M) := h.table (fun z => h.interSet (h.first z) (h.value f (h.second z)))
  (h.classMap_interSet h.classMap_first ((h.classMap_const f).apply h h.classMap_second)) A ω

omit s in
private theorem slice_value {A i : M} (hi : r i N.set) : h.value (slices (h:=h) N.set f A) i = h.interSet A (h.value f i) := by
  simp [slices,h.table_val _ _ _ _ hi]

theorem code : ∃ c, Injection h (h.powerSet (hull h f)) (h.functions N.set (hull h f)) c := by
  have cs : h.ClassMap (slices (h:=h) N.set f) := Model.ClassMap.table_params h
    (h.classMap_interSet h.classMap_first ((h.classMap_const f).apply h h.classMap_second)) h.classMap_id (h.classMap_const _)
  obtain ⟨_,c,fc,ec,_⟩ := cs.onSet h (h.powerSet (hull h f))
  have maps (A : M) : IsFunction r N.set (hull h f) (slices (h:=h) N.set f A) := by
    obtain ⟨_,fa,_⟩ := h.table_function (h.classMap_interSet h.classMap_first ((h.classMap_const f).apply h h.classMap_second)) A N.set
    refine h.IsFunction_of_values fa (fun i hi => s.mem_hull.2 ⟨_,N.succ hi,?_⟩)
    change r (h.value (slices (h:=h) N.set f A) i) _
    rw [slice_value hi,s.succ i hi]
    exact (h.mem_powerSet _ _).2 (fun z hz => (h.mem_interSet.1 hz).2)
  refine ⟨c,⟨h.IsFunction_of_values fc (fun A ha => ec _ ha ▸ h.mem_functions.2 (maps A)),?_⟩⟩
  intro A ha B hb eqn
  have eq' := ((ec _ ha).symm.trans eqn).trans (ec _ hb)
  have sub {A B : M} (ha : r A (h.powerSet (hull h f))) (eqn : slices (h:=h) N.set f A = slices (h:=h) N.set f B) : SubsetOf r A B := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := s.mem_hull.1 ((h.mem_powerSet _ _).1 ha _ hx)
    have eqi := congrArg (fun z => h.value z i) eqn
    change h.value (slices (h:=h) N.set f A) i = h.value (slices (h:=h) N.set f B) i at eqi
    rw [slice_value hi,slice_value hi] at eqi
    exact (h.mem_interSet.1 (eqi ▸ h.mem_interSet.2 ⟨hx,xi⟩)).1
  exact h.extensional _ _ (fun z => ⟨sub ha eq' z,sub hb eq'.symm z⟩)

theorem jonsson (tr : TransitiveSet r D) : ∃ F, Jonsson h N.set (hull h f) F := by
  obtain ⟨c,ic⟩ := s.code
  have e : r h.emptySet (h.value f (h.successor h.emptySet)) := by
    rw [s.succ _ N.zero]
    exact (h.mem_powerSet _ _).2 (fun z hz => (h.not_mem_empty z hz).elim)
  have one : r (h.successor h.emptySet) (h.value f (h.successor (h.successor h.emptySet))) := by
    rw [s.succ _ (N.succ N.zero)]
    exact (h.mem_powerSet _ _).2 (fun z hz => ((h.mem_successor _ _).1 hz).elim (fun eq => eq ▸ e) (fun t => (h.not_mem_empty _ t).elim))
  exact ModelOps.jonsson_of_injection h ic (s.mem_hull.2 ⟨_,N.succ N.zero,e⟩)
    (s.mem_hull.2 ⟨_,N.succ (N.succ N.zero),one⟩) (fun _ ha _ hb => s.pair_mem tr ha hb)

end PowerSequence
end Cotorsion.GBC.Wilson
