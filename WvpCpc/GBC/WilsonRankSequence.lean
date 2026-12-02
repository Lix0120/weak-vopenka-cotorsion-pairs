import WvpCpc.GBC.WilsonLos

namespace Cotorsion.GBC.Wilson
open FilterOn InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

theorem FilterOn.large_class {I F : M} (u : FilterOn h I F) {S : Set M} (cs : S ∈ classes) :
    {j | Large r F (fun a => h.opair j a ∈ S)} ∈ classes := by
  have cls := (h.classMap_classSection cs h.classMap_id (h.classMap_const I)).membership h (h.classMap_const F)
  convert cls using 1
  ext j
  exact u.large_iff (fun a => h.mem_classSection cs)

namespace RankData
variable (R : RankData h)

noncomputable def valueAt (f j a : M) := R.rank (h.value (h.value f j) a)
theorem valueAt_class (f : M) {j a : M → M} (cj : h.ClassMap j) (ca : h.ClassMap a) :
    h.ClassMap (fun p => R.valueAt f (j p) (a p)) :=
  (((h.classMap_const f).apply h cj).apply h ca).comp h R.rank_class

def Decreases (f j a : M) : Prop := ∀ i, r i j → r (R.valueAt f j a) (R.valueAt f i a)

theorem decreases_class (f : M) : {p | R.Decreases f (h.first p) (h.second p)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let p : SetFormula 1 := .allIn 10 (v 0) (.ex 11 (.ex 12 (AlgebraFormula.conjunction [
    .pred 0 (.pair (.pair (v 0) (v 1)) (v 11)),.pred 0 (.pair (.pair (v 10) (v 1)) (v 12)),.mem (v 11) (v 12)])))
  let g (z : M) := R.valueAt f (h.first z) (h.second z)
  have cg : h.ClassMap g := R.valueAt_class f h.classMap_first h.classMap_second
  let w : Fin 2 → M → M := ![h.first,h.second]
  have c := h.formula_class p (K:=fun _ => h.classGraph g) (fun _ => cg) w (fun i => by fin_cases i <;> first | exact h.classMap_first | exact h.classMap_second)
  have graph (x y : M) : h.opair x y ∈ h.classGraph g ↔ y = g x := (h.rel_iff _).symm.trans h.rel_classGraph
  convert c using 1
  ext z
  simp [p,SetFormula.allIn,AlgebraFormula.conjunction,SetFormula.interpret,SetTerm.interpret,Function.update,v,graph,w,g,Decreases]

theorem large_decreases (N : NaturalNumbers h) {I U f : M} (u : FilterOn h I U)
    (step : ∀ j, r j N.set → Large r U (fun a => r (h.value (h.value f (h.successor j)) a) (h.value (h.value f j) a))) :
    ∀ j, r j N.set → Large r U (R.Decreases f j) := by
  let P := {j | Large r U (R.Decreases f j)}
  have c : P ∈ classes := by simpa using u.large_class (R.decreases_class f)
  apply N.induction_class c
  · exact u.large_of_forall (fun _ _ i hi => (h.not_mem_empty i hi).elim)
  · intro j hj ih
    refine u.large_mono (u.large_and (step j hj) ih) (fun a _ H i hi => ?_)
    have rk := R.rank_mem H.1
    rcases (h.mem_successor _ _).1 hi with rfl | ij
    · exact rk
    · exact (R.ordinal _).1 _ (H.2 i ij) _ rk

end RankData
end Cotorsion.GBC.Wilson
