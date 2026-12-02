import WvpCpc.GBC.HomLinearCombination
import WvpCpc.GBC.MaterialEvaluation
import WvpCpc.GBC.FiniteCardinality

namespace Cotorsion.GBC.InternalInteger.HomFamily
open InternalModule FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
local notation "K" => Coefficients.integer N
noncomputable section

structure Coordinates (I : M) (X Y : Fields M) (g e : M) : Prop where
  inj : Injection h (homs (h:=h) (carrier N) X Y) (coefficients K I) e
  surj : Surjection h (homs (h:=h) (carrier N) X Y) (coefficients K I) e
  add : ∀ f, Linear h (carrier N) X Y f → ∀ d, Linear h (carrier N) X Y d → ∀ t, Linear h (carrier N) X Y t →
    (∀ x, r x (X 0) → h.value t x=h.bin (Y 2) (h.value f x) (h.value d x)) →
    h.value e t=h.bin (FreeModule.add K I) (h.value e f) (h.value e d)
  basis : ∀ i, r i I → h.value e (h.value g i)=FreeModule.basis K I i

variable {N} {I g e : M} {X Y : Fields M} (F : LinearFamily N I X Y g)
variable (A : RightModule h (fields N) X) (B : RightModule h (fields N) Y)

include F A B in
theorem Coordinates.combination_inverse (E : Coordinates N I X Y g e) {v : M} (mv : r v (coefficients K I)) :
    h.value e (combination N I X Y g v)=v := by
  obtain ⟨p,ip,ev⟩ := E.surj.section_injection
  have lp {w : M} (mw : r w (coefficients K I)) : Linear h (carrier N) X Y (h.value p w) :=
    mem_homs.1 (h.value_mem ip.func mw)
  have add {v w : M} (mv : r v (coefficients K I)) (mw : r w (coefficients K I)) (x : M) (mx : r x (X 0)) :
      h.bin p (h.bin (FreeModule.add K I) v w) x = h.bin (Y 2) (h.bin p v x) (h.bin p w x) := by
    obtain ⟨t,lt,et⟩ := ((AdditiveValues.of_linear (lp mv)).sum N B (AdditiveValues.of_linear (lp mw))).code N A B
    have ms := h.bin_mem (FreeModule.add_function K I) mv mw
    have eq : h.value e t=h.bin (FreeModule.add K I) v w := by
      rw [E.add _ (lp mv) _ (lp mw) _ lt et,ev _ mv,ev _ mw]
    have same := E.inj.inj _ (h.value_mem ip.func ms) t (mem_homs.2 lt) ((ev _ ms).trans eq.symm)
    exact (congrArg (fun f => h.value f x) same).trans (et x mx)
  have basis {i : M} (mi : r i I) : h.value p (FreeModule.basis K I i)=h.value g i :=
    E.inj.inj _ (h.value_mem ip.func (basis_mem K mi)) _ (mem_homs.2 (F.linear _ mi))
      ((ev _ (basis_mem K mi)).trans (E.basis _ mi).symm)
  have same : h.value p v=combination N I X Y g v := by
    apply h.function_ext (lp mv).func (F.linear_combination A B mv).func
    intro x mx
    have P : AdditiveValues (h:=h) (FreeModule.fields K I) Y (fun v => h.bin p v x) :=
      ⟨((h.classMap_const p).apply h h.classMap_id).apply h (h.classMap_const x),
        fun _ mw => h.value_mem (lp mw).func mx,fun _ mw _ md => add mw md x mx⟩
    refine (P.ext_basis N B (F.values B mx) ?_ mv).trans (combination_value N mx).symm
    intro i mi
    exact (congrArg (fun t => h.value t x) (basis mi)).trans (F.evaluate_basis B mx mi).symm
  exact same ▸ ev _ mv

include F A B in
theorem Coordinates.unique_combination (E : Coordinates N I X Y g e) {f : M} (L : Linear h (carrier N) X Y f) :
    ∃! v, r v (coefficients K I) ∧ combination N I X Y g v=f := by
  have mf := mem_homs.2 L
  have mv := h.value_mem E.inj.func mf
  refine ⟨h.value e f,⟨mv,E.inj.inj _ (mem_homs.2 (F.linear_combination A B mv)) _ mf (E.combination_inverse F A B mv)⟩,?_⟩
  rintro v ⟨m,rfl⟩
  exact (E.combination_inverse F A B m).symm

end
end Cotorsion.GBC.InternalInteger.HomFamily
