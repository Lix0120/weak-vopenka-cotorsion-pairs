import WvpCpc.GBC.ComplexMaterialCPC
import WvpCpc.GBC.ComplexTotalClasses
import WvpCpc.GBC.OrthogonalClasses

namespace Cotorsion.GBC
open CategoryTheory InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section

theorem Model.ClassMap.image_admitted {f : M → M} (hf : h.ClassMap f) {D : Set M} (hd : D∈classes) :
    f '' D ∈ classes := by
  let p : Elementary 2 1 := .ex ((Elementary.pred 0 0).conj (.relation 1 0 1))
  let K := ![D,h.classGraph f]
  have H := h.comprehension p K (fun i => by fin_cases i <;> first | exact hd | exact hf) Fin.elim0
  convert H using 1
  ext x
  change (∃ y, y∈D ∧ f y=x) ↔ _
  simp only [p,K,Elementary.classOf,Set.mem_setOf_eq,Elementary.realize_ex,Elementary.realize_conj,
    Elementary.realize_relation,Elementary.realize,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.cons_zero,Fin.cons_succ,h.rel_classGraph]
  change (∃ y, y∈D ∧ f y=x) ↔ ∃ y, y∈D ∧ Rel r (h.classGraph f) y x
  simp only [h.rel_classGraph]
  exact exists_congr (fun y=>and_congr_right (fun _=>eq_comm))

namespace MaterialModuleCat
variable (A : RingAxioms h R) (C : Fin 2 → Set M) [abel : Abelian (MaterialModuleCat h R)]

include abel A in
theorem pair_of_internal (p : IsPair h C R) : IsCotorsionPair (codedClass (h:=h) (R:=R) (C 0)) (codedClass (C 1)) := by
  constructor
  · intro X
    apply (p.1 X.fields ((isModule_iff_rightModule h C R _).2 X.module)).trans
    constructor
    · intro z Y hy
      exact (extOrth_iff_internal A C X Y).2 (z Y.fields ((isModule_iff_rightModule h C R _).2 Y.module) hy)
    · intro z Y mY hy
      let V : MaterialModuleCat h R := ⟨Y,(isModule_iff_rightModule h C R _).1 mY⟩
      exact (extOrth_iff_internal A C X V).1 (z V hy)
  · intro Y
    apply (p.2 Y.fields ((isModule_iff_rightModule h C R _).2 Y.module)).trans
    constructor
    · intro z X hx
      exact (extOrth_iff_internal A C X Y).2 (z X.fields ((isModule_iff_rightModule h C R _).2 X.module) hx)
    · intro z X mX hx
      let U : MaterialModuleCat h R := ⟨X,(isModule_iff_rightModule h C R _).1 mX⟩
      exact (extOrth_iff_internal A C U Y).1 (z U hx)

include abel A in
theorem cogenerated_complete_of_cpc (cpc : SatisfiesCPC r classes) {D : Set M} (hd : D∈classes) :
    ∃ C : Fin 2 → Set M, (∀ i, C i∈classes) ∧
      (∀ X : MaterialModuleCat h R, codedClass (C 0) X ↔ ∀ Y, codedClass D Y → ExtOrth X Y) ∧
      IsCotorsionPair (codedClass (h:=h) (R:=R) (C 0)) (codedClass (C 1)) ∧
      IsComplete (codedClass (h:=h) (R:=R) (C 0)) (codedClass (C 1)) := by
  obtain ⟨C,hC,p,left,_⟩ := cogenerated_pair h R hd
  let cp := pair_of_internal A C p
  refine ⟨C,hC,?_,cp,complete_of_cpc A C cpc hC cp⟩
  intro X
  apply (left X.fields ((isModule_iff_rightModule h C R _).2 X.module)).trans
  constructor
  · intro z Y hy
    exact (extOrth_iff_internal A C X Y).2 (z Y.fields ((isModule_iff_rightModule h C R _).2 Y.module) hy)
  · intro z Y mY hy
    let V : MaterialModuleCat h R := ⟨Y,(isModule_iff_rightModule h C R _).1 mY⟩
    exact (extOrth_iff_internal A C X V).1 (z V hy)

end MaterialModuleCat
end
end Cotorsion.GBC
