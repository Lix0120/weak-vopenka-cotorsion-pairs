import WvpCpc.GBC.ComplexRepresentation

namespace Cotorsion.GBC.InternalModule.Complex.PointPresentation
open MulOpposite
universe u v w t
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {S : Type v} [Ring S] {P : ScalarPresentation h R S}
variable {X Y : Fields M} {V : Type w} [AddCommGroup V] [Module Sᵐᵒᵖ V] {W : Type t} [AddCommGroup W] [Module Sᵐᵒᵖ W]
variable (C : PointPresentation P X V) (D : PointPresentation P Y W)

def decode {x : M} (m : r x (X 0)) := ((C.members x).1 m).choose
theorem val_decode {x : M} (m : r x (X 0)) : C.val (C.decode m)=x := ((C.members x).1 m).choose_spec.symm

theorem material_linear (L : V →ₗ[Sᵐᵒᵖ] W) {f : M} {U : M} (F : IsFunction r (X 0) U f)
    (ev : ∀ v, h.value f (C.val v)=D.val (L v)) : Linear h (R 0) X Y f := by
  refine ⟨h.IsFunction_of_values F (fun x mx => ?_),?_,?_⟩
  · obtain ⟨v,rfl⟩ := (C.members x).1 mx
    exact (ev v).symm ▸ D.mem _
  · intro x mx y my
    obtain ⟨a,rfl⟩ := (C.members x).1 mx
    obtain ⟨b,rfl⟩ := (C.members y).1 my
    rw [C.add,ev,L.map_add,ev,ev,D.add]
  · intro s ms x mx
    obtain ⟨a,rfl⟩ := (P.members s).1 ms
    obtain ⟨v,rfl⟩ := (C.members x).1 mx
    rw [C.smul,ev,L.map_smul,ev,D.smul]

def nativeMap {f : M} (F : Linear h (R 0) X Y f) : V →ₗ[Sᵐᵒᵖ] W where
  toFun x := D.decode (h.value_mem F.func (C.mem x))
  map_add' x y := D.inj (by rw [D.val_decode,← C.add,F.map_add _ (C.mem x) _ (C.mem y),← D.add,D.val_decode,D.val_decode])
  map_smul' a x := D.inj (by
    change D.val (D.decode (h.value_mem F.func (C.mem (op a.unop • x)))) = D.val (op a.unop • D.decode (h.value_mem F.func (C.mem x)))
    rw [D.val_decode,← C.smul,F.map_smul _ ((P.members _).2 ⟨a.unop,rfl⟩) _ (C.mem x),← D.smul,D.val_decode])

theorem nativeMap_value {f : M} (F : Linear h (R 0) X Y f) (x : V) : D.val (C.nativeMap D F x)=h.value f (C.val x) := D.val_decode (h.value_mem F.func (C.mem x))

end
end Cotorsion.GBC.InternalModule.Complex.PointPresentation
