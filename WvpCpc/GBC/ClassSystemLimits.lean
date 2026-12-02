import WvpCpc.GBC.ClassSystemStages
import WvpCpc.GBC.ExtensionCodes

namespace Cotorsion.GBC.InternalModule.OrdinalSystem
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
variable {C : Fin 2 → Set M} {T : OrdinalSystem h R}

/-- A class of limit cones for the diagrams with center A₀. -/
structure Stages (T : OrdinalSystem h R) (C : Fin 2 → Set M) where
  obj : M → Fields M
  π : M → M
  obj_class : ∀ k, h.ClassMap (fun a => obj a k)
  π_class : h.ClassMap π
  limit : ∀ a, OrdinalIn r a → (T.star a).IsLimit h C R (obj a) (π a)

theorem stages_exist (T : OrdinalSystem h R) (ring : RingAxioms h R) (cc : ∀ i, C i ∈ classes) : Nonempty (Stages T C) := by
  obtain ⟨L,cL,sub,exists'⟩ := Diagram.limit_choice h C R cc ring
  obtain ⟨g,cg,ev⟩ := h.choiceMap cL
  let c (a : M) := g ((T.star a).code h)
  have hc : h.ClassMap c := T.star_class.comp h cg
  refine ⟨⟨fun a => readFields h (h.first (c a)),fun a => h.second (c a),
    fun k => (hc.comp h h.classMap_first).comp h (readFields_class h k),hc.comp h h.classMap_second,?_⟩⟩
  intro a oa
  obtain ⟨B,X,π,e,H⟩ := sub ((h.rel_iff _).1 (ev _ (exists' (T.star a) (T.star_wellFormed oa)).exists))
  obtain ⟨d,u⟩ := h.opair_inj e
  have hd := Diagram.code_injective h d
  have eqn : c a = h.opair (InternalModule.code h X) π := u
  simpa [eqn,hd] using H

namespace Stages
variable (P : Stages T C)
noncomputable section

def leg (a i : M) := h.value (P.π a) i
theorem leg_class {a i : M → M} (ca : h.ClassMap a) (ci : h.ClassMap i) : h.ClassMap (fun x => P.leg (a x) (i x)) := (ca.comp h P.π_class).apply h ci

theorem module {a : M} (oa : OrdinalIn r a) : RightModule h R (P.obj a) := (isModule_iff_rightModule h C R _).1 (P.limit a oa).1

theorem leg_linear {a i : M} (oa : OrdinalIn r a) (hi : r i (indices h a)) :
    Linear h (R 0) (P.obj a) (T.obj i) (P.leg a i) := T.star_stage hi ▸ (P.limit a oa).2.1.1 i hi

theorem leg_root {a i x : M} (oa : OrdinalIn r a) (hi : r i (indices h a)) (hx : r x (P.obj a 0)) :
    h.value (T.map h.emptySet i) (h.value (P.leg a i) x) = h.value (P.leg a h.emptySet) x := by
  have edge := (T.star_edge (a:=a)).2 ⟨rfl,hi⟩
  exact T.star_arrow edge ▸ (P.limit a oa).2.1.2 _ (zero_index a) _ hi edge x hx

theorem ext {a x y : M} (ring : RingAxioms h R) (oa : OrdinalIn r a) (hx : r x (P.obj a 0)) (hy : r y (P.obj a 0))
    (e : ∀ i, r i (indices h a) → h.value (P.leg a i) x = h.value (P.leg a i) y) : x = y :=
  (P.limit a oa).ext_points ring (T.star_wellFormed oa) hx hy e

private theorem cones {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b) (ab : r a b ∨ a=b) :
    (T.star a).IsCone h R (P.obj b) (P.π b) := by
  have inc := indices_mono (h:=h) ((h.ordinal_subset oa ob).2 ab)
  refine ⟨fun i hi => T.star_stage hi ▸ P.leg_linear ob (inc i hi),?_⟩
  intro i hi k hk e x hx
  obtain ⟨rfl,_⟩ := T.star_edge.1 e
  rw [T.star_arrow e]
  exact P.leg_root ob (inc k hk) hx

def Restricts (a b f : M) := Linear h (R 0) (P.obj b) (P.obj a) f ∧
  ∀ i, r i (indices h a) → ∀ x, r x (P.obj b 0) → h.value (P.leg a i) (h.value f x) = h.value (P.leg b i) x

theorem restriction_unique {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b) (ab : r a b ∨ a=b) :
    ∃! f, P.Restricts a b f := (P.limit a oa).2.2 (P.obj b) (P.limit b ob).1 (P.π b) (P.cones oa ob ab)

private def restrictionClass := {p | P.Restricts (h.first (h.first p)) (h.second (h.first p)) (h.second p)}

private theorem restrictionClass_mem : P.restrictionClass ∈ classes := by
  let a := h.first ∘ h.first
  let b := h.second ∘ h.first
  have ca : h.ClassMap a := h.classMap_first.comp h h.classMap_first
  have cb : h.ClassMap b := h.classMap_first.comp h h.classMap_second
  let v := Expr.var (A:=ℕ)
  let F : SetFormula 0 := .conj (AlgebraFormula.linear.call [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9])
    (.allIn 16 (v 10) (.allIn 17 (v 1) (.eq (.app (.app (v 11) (v 16)) (.app (v 9) (v 17))) (.app (.app (v 12) (v 16)) (v 17)))))
  let w : Fin 13 → M → M := ![fun _ => R 0,fun z => P.obj (b z) 0,fun z => P.obj (b z) 1,fun z => P.obj (b z) 2,fun z => P.obj (b z) 3,
    fun z => P.obj (a z) 0,fun z => P.obj (a z) 1,fun z => P.obj (a z) 2,fun z => P.obj (a z) 3,
    h.second,indices h ∘ a,P.π ∘ a,P.π ∘ b]
  have cw : ∀ i, h.ClassMap (w i) := by
    intro i
    fin_cases i
    · exact h.classMap_const _
    · exact cb.comp h (P.obj_class 0)
    · exact cb.comp h (P.obj_class 1)
    · exact cb.comp h (P.obj_class 2)
    · exact cb.comp h (P.obj_class 3)
    · exact ca.comp h (P.obj_class 0)
    · exact ca.comp h (P.obj_class 1)
    · exact ca.comp h (P.obj_class 2)
    · exact ca.comp h (P.obj_class 3)
    · exact h.classMap_second
    · exact ca.comp h indices_class
    · exact ca.comp h P.π_class
    · exact cb.comp h P.π_class
  have cl := h.formula_class F (K:=Fin.elim0) (fun i => i.elim0) w cw
  convert cl using 1
  ext z
  simp only [Set.mem_setOf_eq,F,SetFormula.interpret,SetFormula.interpret_call,SetFormula.allIn,SetTerm.interpret,Function.update,v,interpret_linear]
  have eta (x : Fields M) : ![x 0,x 1,x 2,x 3] = x := by funext i; fin_cases i <;> rfl
  change P.Restricts (a z) (b z) (h.second z) ↔ Linear h (R 0) ![P.obj (b z) 0,P.obj (b z) 1,P.obj (b z) 2,P.obj (b z) 3]
    ![P.obj (a z) 0,P.obj (a z) 1,P.obj (a z) 2,P.obj (a z) 3] (h.second z) ∧ _
  rw [eta,eta]
  rfl

theorem restriction_choice : ∃ p : M → M, h.ClassMap p ∧ ∀ a b, OrdinalIn r a → OrdinalIn r b → (r a b ∨ a=b) →
    P.Restricts a b (p (h.opair a b)) := by
  have rel (a b t : M) : Rel r P.restrictionClass (h.opair a b) t ↔ P.Restricts a b t := by simp [h.rel_iff,restrictionClass]
  obtain ⟨p,cp,ep⟩ := h.choiceMap P.restrictionClass_mem
  refine ⟨p,cp,fun a b oa ob ab => (rel _ _ _).1 (ep _ ?_)⟩
  obtain ⟨t,ft,_⟩ := P.restriction_unique oa ob ab
  exact ⟨t,(rel a b t).2 ft⟩

end
end Stages
end Cotorsion.GBC.InternalModule.OrdinalSystem
