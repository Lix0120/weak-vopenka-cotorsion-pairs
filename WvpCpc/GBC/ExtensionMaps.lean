import WvpCpc.GBC.PushoutExtensions
import WvpCpc.GBC.PullbackExtensions

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {B E A C D : Fields M} {j p t u v : M}
variable (P : ExtensionAlong (h:=h) R B E A j p C t) (Q : ExtensionAlong (h:=h) R B E A j p D u)

namespace ExtensionAlong
structure Map (v a : M) : Prop where
  linear : Linear h (R 0) Q.obj P.obj a
  on_source : ∀ x, r x (E 0) → h.value a (h.value Q.quotient x) = h.value P.quotient x
  on_kernel : ∀ x, r x (D 0) → h.value a (h.value Q.inclusion x) = h.value P.inclusion (h.value v x)
  on_target : ∀ x, r x (Q.obj 0) → h.value P.projection (h.value a x) = h.value Q.projection x
  onto : ∀ y, r y (P.obj 0) → ∃ x, r x (Q.obj 0) ∧ h.value a x = y

variable {P Q}
theorem Map.unique {a b : M} (fa : Map P Q v a) (fb : Map P Q v b) : a = b := by
  apply h.function_ext fa.linear.func fb.linear.func
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Q.quotient_spec.onto _ hx
  exact (fa.on_source _ hz).trans (fb.on_source _ hz).symm

variable (P Q)
theorem map_exists (hB : RightModule h R B) (hE : RightModule h R E) (hC : RightModule h R C) (hD : RightModule h R D)
    (seq : ExactSequence h (R 0) B E A j p) (ft : Linear h (R 0) B C t) (fu : Linear h (R 0) B D u)
    (su : ∀ d, r d (D 0) → ∃ b, r b (B 0) ∧ h.value u b = d) (fv : Linear h (R 0) D C v)
    (eq : ∀ x, r x (B 0) → h.value v (h.value u x) = h.value t x) : ∃! a, Map P Q v a := by
  have cl := (kernel_closed h hB hD fu).image hB hE seq.left
  have cl' := (kernel_closed h hB hC ft).image hB hE seq.left
  have kill (x : M) (hx : r x (pushoutKernel h B D j u)) : h.value P.quotient x = P.obj 1 := by
    obtain ⟨b,hb,rfl⟩ := h.mem_image.1 hx
    obtain ⟨hb,ee⟩ := (mem_kernelCarrier h).1 hb
    have en := (eq b hb).symm.trans ((congrArg (h.value v) ee).trans (fv.map_zero h hD hC))
    exact (P.quotient_spec.kernel hE cl' (h.value_mem seq.left.func hb)).2 (h.mem_image.2 ⟨b,(mem_kernelCarrier h).2 ⟨hb,en⟩,rfl⟩)
  obtain ⟨a,⟨lin,ea⟩,_⟩ := Q.quotient_spec.desc hE cl P.quotient_spec.module P.quotient_spec.linear kill
  have fq : Map P Q v a := by
    refine ⟨lin,ea,fun x hx => ?_,fun x hx => ?_,fun y hy => ?_⟩
    · obtain ⟨b,hb,rfl⟩ := su x hx
      rw [← Q.left_comm b hb,ea _ (h.value_mem seq.left.func hb),P.left_comm b hb,eq b hb]
    · obtain ⟨z,hz,rfl⟩ := Q.quotient_spec.onto _ hx
      rw [ea _ hz,P.right_comm _ hz,Q.right_comm _ hz]
    · obtain ⟨z,hz,rfl⟩ := P.quotient_spec.onto _ hy
      exact ⟨h.value Q.quotient z,h.value_mem Q.quotient_spec.linear.func hz,ea z hz⟩
  exact ⟨a,fq,fun _ ff => ff.unique fq⟩

variable {P Q}
theorem Map.exact {W : Fields M} (hW : RightModule h R W) (hC : RightModule h R C) (hA : RightModule h R A) {k a : M} (base : ExactSequence h (R 0) W D C k v) (fa : Map P Q v a) :
    ExactSequence h (R 0) W Q.obj P.obj (h.compose k Q.inclusion) a := by
  refine ⟨base.left.compose h hW Q.exact.left,fa.linear,fun x hx y hy e => ?_,fa.onto,fun z hz => ?_⟩
  · rw [h.compose_value base.left.func hx,h.compose_value base.left.func hy] at e
    exact base.injective x hx y hy (Q.exact.injective _ (h.value_mem base.left.func hx) _ (h.value_mem base.left.func hy) e)
  · constructor
    · intro e
      have pp := (fa.on_target _ hz).symm.trans ((congrArg (h.value P.projection) e).trans
        (P.exact.right.map_zero h P.quotient_spec.module hA))
      obtain ⟨d,hd,ed⟩ := (Q.exact.exact _ hz).1 pp
      have eqv := (fa.on_kernel d hd).symm.trans ((congrArg (h.value a) ed).trans e)
      have zero := (base.exact _ hd).1 (P.exact.injective _ (h.value_mem base.right.func hd) _ hC.zero_mem (eqv.trans (P.exact.left.map_zero h hC P.quotient_spec.module).symm))
      obtain ⟨w,hw,ew⟩ := zero
      exact ⟨w,hw,(h.compose_value base.left.func hw).trans ((congrArg (h.value Q.inclusion) ew).trans ed)⟩
    · rintro ⟨w,hw,rfl⟩
      rw [h.compose_value base.left.func hw,fa.on_kernel _ (h.value_mem base.left.func hw),
        (base.exact _ (h.value_mem base.left.func hw)).2 ⟨w,hw,rfl⟩]
      exact P.exact.left.map_zero h hC P.quotient_spec.module

end ExtensionAlong
end Cotorsion.GBC.InternalModule
