import WvpCpc.GBC.CoherentEndAdditive

namespace Cotorsion.GBC.InternalModule.CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {X Y Z : Fields M}

theorem sum_comp {f g e : M} (B : RightModule h R Y) (C : RightModule h R Z)
    (F : Linear h (R 0) X Y f) (G : Linear h (R 0) X Y g) (E : Linear h (R 0) Y Z e) :
    h.compose (sumMap (h:=h) (X 0) (Y 2) f g) e=sumMap (h:=h) (X 0) (Z 2) (h.compose f e) (h.compose g e) := by
  have fg := sumMap_func B.add_func F.func G.func
  apply h.function_ext (h.compose_function fg E.func) (sumMap_func C.add_func (h.compose_function F.func E.func) (h.compose_function G.func E.func))
  intro x mx
  rw [h.compose_value fg mx,sumMap_value _ mx,E.map_add _ (h.value_mem F.func mx) _ (h.value_mem G.func mx),sumMap_value _ mx,h.compose_value F.func mx,h.compose_value G.func mx]

theorem comp_sum {f g e : M} (C : RightModule h R Z)
    (E : Linear h (R 0) X Y e) (F : Linear h (R 0) Y Z f) (G : Linear h (R 0) Y Z g) :
    h.compose e (sumMap (h:=h) (Y 0) (Z 2) f g)=sumMap (h:=h) (X 0) (Z 2) (h.compose e f) (h.compose e g) := by
  apply h.function_ext (h.compose_function E.func (sumMap_func C.add_func F.func G.func))
    (sumMap_func C.add_func (h.compose_function E.func F.func) (h.compose_function E.func G.func))
  intro x mx
  rw [h.compose_value E.func mx,sumMap_value _ (h.value_mem E.func mx),sumMap_value _ mx,h.compose_value E.func mx,h.compose_value E.func mx]

theorem zero_comp {e : M} (A : RightModule h R X) (B : RightModule h R Y) (C : RightModule h R Z) (E : Linear h (R 0) Y Z e) :
    h.compose (constantMap h (X 0) (Y 1)) e=constantMap h (X 0) (Z 1) := by
  have f := (zero_linear h A B).func
  apply h.function_ext (h.compose_function f E.func) (zero_linear h A C).func
  intro x mx
  rw [h.compose_value f mx,constantMap_value h _ mx,E.map_zero h B C,constantMap_value h _ mx]

theorem comp_zero {e : M} (A : RightModule h R X) (B : RightModule h R Y) (C : RightModule h R Z) (E : Linear h (R 0) X Y e) :
    h.compose e (constantMap h (Y 0) (Z 1))=constantMap h (X 0) (Z 1) := by
  apply h.function_ext (h.compose_function E.func (zero_linear h B C).func) (zero_linear h A C).func
  intro x mx
  rw [h.compose_value E.func mx,constantMap_value h _ (h.value_mem E.func mx),constantMap_value h _ mx]

def multiplication (E : M) := operation E E (h.classMap_compose h.classMap_second h.classMap_first)
theorem multiplication_eq {E f g : M} (mf : r f E) (mg : r g E) :
    h.bin (multiplication (h:=h) E) f g=h.compose g f := by
  simpa only [h.first_pair,h.second_pair] using operation_value (h.classMap_compose h.classMap_second h.classMap_first) mf mg

def action (E H : M) := operation E H (h.classMap_compose h.classMap_first h.classMap_second)
theorem action_eq {E H f s : M} (ms : r s E) (mf : r f H) : h.bin (action (h:=h) E H) s f=h.compose s f := by
  simpa only [h.first_pair,h.second_pair] using operation_value (h.classMap_compose h.classMap_first h.classMap_second) ms mf

abbrev endSet (R : RingFields M) (G : Fields M) := homsOf (h:=h) R G G

def ring (R : RingFields M) (G : Fields M) : RingFields M :=
  let E := endSet (h:=h) R G
  ![E,constantMap h (G 0) (G 1),h.identity (G 0),addition (h:=h) (G 0) (G 2) E,multiplication (h:=h) E]

def phi (R : RingFields M) (G X : Fields M) : Fields M :=
  let E := endSet (h:=h) R G
  let H := homsOf (h:=h) R G X
  ![H,constantMap h (G 0) (X 1),addition (h:=h) (G 0) (X 2) H,action (h:=h) E H]

theorem ring_axioms (A : RightModule h R X) : RingAxioms h (ring (h:=h) R X) := by
  let E := endSet (h:=h) R X
  have mul {f g : M} (mf : r f E) (mg : r g E) : r (h.compose g f) E := mem_homs.2 (Linear.compose h A (mem_homs.1 mg) (mem_homs.1 mf))
  have idm := mem_homs.2 (Linear.identity h X A)
  have plus {f g : M} (mf : r f E) (mg : r g E) := mem_homs.2 (sumMap_linear A A (mem_homs.1 mf) (mem_homs.1 mg))
  have func : IsFunction r E (h.functions E E) (multiplication (h:=h) E) := by
    apply operation_func
    intro f mf g mg
    simpa only [h.first_pair,h.second_pair] using mul mf mg
  refine ⟨homs_additive A A,idm,func,?_,?_,?_,?_,?_⟩
  · intro f mf g mg k mk
    change r f E at mf
    change r g E at mg
    change r k E at mk
    change h.bin (multiplication (h:=h) E) (h.bin (multiplication (h:=h) E) f g) k=h.bin (multiplication (h:=h) E) f (h.bin (multiplication (h:=h) E) g k)
    rw [multiplication_eq (h:=h) mf mg,multiplication_eq (h:=h) (mul mf mg) mk,multiplication_eq (h:=h) mg mk,multiplication_eq (h:=h) mf (mul mg mk)]
    exact (Model.compose_assoc_values (mem_homs.1 mk).func (mem_homs.1 mg).func (mem_homs.1 mf).func).symm
  · intro f mf
    exact (multiplication_eq idm mf).trans (Model.compose_identity_values (mem_homs.1 mf).func)
  · intro f mf
    exact (multiplication_eq mf idm).trans (Model.identity_compose_values (mem_homs.1 mf).func)
  · intro f mf g mg k mk
    exact (congrArg (h.bin (multiplication (h:=h) E) f) (addition_eq mg mk)).trans
      ((multiplication_eq mf (plus mg mk)).trans ((sum_comp A A (mem_homs.1 mg) (mem_homs.1 mk) (mem_homs.1 mf)).trans
        ((addition_eq (mul mf mg) (mul mf mk)).symm.trans (congrArg₂ (h.bin (addition (h:=h) (X 0) (X 2) E)) (multiplication_eq mf mg).symm (multiplication_eq mf mk).symm))))
  · intro f mf g mg k mk
    exact (congrArg (fun a => h.bin (multiplication (h:=h) E) a k) (addition_eq mf mg)).trans
      ((multiplication_eq (plus mf mg) mk).trans ((comp_sum A (mem_homs.1 mk) (mem_homs.1 mf) (mem_homs.1 mg)).trans
        ((addition_eq (mul mf mk) (mul mg mk)).symm.trans (congrArg₂ (h.bin (addition (h:=h) (X 0) (X 2) E)) (multiplication_eq mf mk).symm (multiplication_eq mg mk).symm))))

end
end Cotorsion.GBC.InternalModule.CoherentEnd
