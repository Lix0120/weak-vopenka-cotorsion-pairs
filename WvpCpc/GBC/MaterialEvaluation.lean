import WvpCpc.GBC.PointedPresentation
import WvpCpc.GBC.WilsonCardinal

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

private theorem homs_class (R : M) (X Y : Fields M) : {g | Linear h R X Y g} ∈ classes := by
  let v : Fin 10 → M → M := ![fun _ => R,fun _ => X 0,fun _ => X 1,fun _ => X 2,fun _ => X 3,
    fun _ => Y 0,fun _ => Y 1,fun _ => Y 2,fun _ => Y 3,id]
  have c := h.formula_class (AlgebraFormula.linear (k:=0)) (K:=Fin.elim0) (fun i => i.elim0) v (fun i => by
    fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
  convert c using 1
  ext x
  simp only [Set.mem_setOf_eq,interpret_linear]
  have eta (Z : Fields M) : ![Z 0,Z 1,Z 2,Z 3]=Z := by funext i; fin_cases i <;> rfl
  change Linear h R X Y x ↔ Linear h R ![X 0,X 1,X 2,X 3] ![Y 0,Y 1,Y 2,Y 3] x
  rw [eta X,eta Y]

def homs (R : M) (X Y : Fields M) := (h.separation _ (homs_class (h:=h) R X Y) (h.functions (X 0) (Y 0))).choose

@[simp] theorem mem_homs {R : M} {X Y : Fields M} {g : M} : r g (homs (h:=h) R X Y) ↔ Linear h R X Y g := by
  rw [homs,(h.separation _ (homs_class (h:=h) R X Y) _).choose_spec]
  exact ⟨And.right,fun m => ⟨h.mem_functions.2 m.func,m⟩⟩

namespace PointedRightAction.Presentation
variable (N : Coefficients h) {S : MaterialMonoidWithZero h} {P Q : PointedRightAction S} (D : Presentation P)
variable (E : P.Extension N) (F : Q.Extension N) (A : ContractedMonoidRing.Algebra N S)

def evalHom (g : M) := D.evaluate (Extension.evaluate (P:=P) N g)

theorem evalHom_class : h.ClassMap (D.evalHom N) :=
  (h.classMap_first.apply h (h.classMap_second.comp h (P.elem_class N))).table_params h h.classMap_id (h.classMap_const _) |>.comp h
    ((h.classMap_first.apply h (h.classMap_second.comp h D.inc_class)).table_params h h.classMap_id (h.classMap_const _))

theorem evalHom_value {g d : M} (hd : r d D.stages) :
    h.value (D.evalHom N g) d = h.value g (P.elem N (D.inc d)) :=
  (D.evaluate_value _ _ hd).trans (Extension.evaluate_value N g _ ((P.nonzero _).1 (D.inc_basis _ hd)).1)

/-- The hom set, the inverse limit, and their evaluation bijection are sets of the model. -/
theorem internal_evaluation : ∃ Z e, (∀ z, r z Z ↔ D.Section N F z) ∧
    Injection h (homs (h:=h) (A.fields 0) E.fields F.fields) Z e ∧
    Surjection h (homs (h:=h) (A.fields 0) E.fields F.fields) Z e ∧
    ∀ g, Linear h (A.fields 0) E.fields F.fields g → ∀ d, r d D.stages →
      h.value (h.value e g) d = h.value g (P.elem N (D.inc d)) := by
  let L := homs (h:=h) (A.fields 0) E.fields F.fields
  let eqv := D.homEquiv N F A E
  obtain ⟨Z,e,ff,ev,sur⟩ := (D.evalHom_class N).onSet h L
  refine ⟨Z,e,fun z => ?_,⟨ff,?_⟩,⟨ff,?_⟩,fun g lg d hd => (congrArg (fun t => h.value t d) (ev g (mem_homs.2 lg))).trans (D.evalHom_value N hd)⟩
  · constructor
    · intro hz
      obtain ⟨g,mg,rfl⟩ := (sur z).1 hz
      exact (eqv ⟨g,mem_homs.1 mg⟩).2
    · intro sz
      obtain ⟨⟨g,lg⟩,eg⟩ := eqv.surjective ⟨z,sz⟩
      exact (sur z).2 ⟨g,mem_homs.2 lg,(congrArg Subtype.val eg).symm⟩
  · intro a ma b mb eqn
    have image := (ev _ ma).symm.trans (eqn.trans (ev _ mb))
    exact congrArg Subtype.val (eqv.injective (Subtype.ext (show (eqv ⟨a,mem_homs.1 ma⟩).1 = (eqv ⟨b,mem_homs.1 mb⟩).1 from image)))
  · intro z hz
    obtain ⟨g,mg,eqn⟩ := (sur z).1 hz
    exact ⟨g,mg,(ev _ mg).trans eqn.symm⟩

end PointedRightAction.Presentation
end
end Cotorsion.GBC.InternalModule
