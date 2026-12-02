import WvpCpc.GBC.GraphGroupFunctor
import WvpCpc.GBC.SubmoduleCodomain

namespace Cotorsion.GBC.BoundedGraph.GroupRepresentation
open Wilson InternalModule InternalPadic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable (P : GroupRepresentation N)
noncomputable section

abbrev A := Corner.V (Coefficients.integer N) N.set
abbrev H (X Y : M) := Corner.H (Coefficients.integer N) X Y

def act (a : A (N:=N)) := h.value P.ring.action a.1

theorem act_end (a : A (N:=N)) : P.D.End (P.act a) := mem_homs.1 (h.value_mem P.ring.injective.func a.2)

theorem act_mul (a b : A (N:=N)) (x : M) (hx : r x P.D.group) :
    h.value (P.act ((graphAlgebra N).B.op a b)) x=h.value (P.act a) (h.value (P.act b) x) := by
  have e := P.ring.mul a b
  rw [P.product] at e
  exact (congrArg (h.value · x) e).trans (h.compose_value (P.act_end b).func hx)

theorem act_inj {a b : A (N:=N)} (e : P.act a=P.act b) : a=b := Subtype.ext (P.ring.injective.inj _ a.2 _ b.2 e)

variable {X Y f : M}
abbrev Linear {X Y : M} (f : M) := InternalModule.Linear h (integerRing N 0) (P.obj X) (P.obj Y) f

def extend (X f : M) := h.compose (P.endo (identity h X)) f

theorem project {X : M} (hx : r X (objects h N.set)) :
    InternalModule.Linear h (integerRing N 0) P.D.moduleFields (P.obj X) (P.endo (identity h X)) :=
  (P.endo_linear (identity_mem h hx)).corestrict (fun x hm=>h.mem_image.2 ⟨x,hm,rfl⟩)

theorem extend_linear (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (F : P.Linear (X:=X) (Y:=Y) f) : P.D.End (P.extend X f) :=
  InternalModule.Linear.compose h P.D.module (P.project hx) ((P.space_closed hy).widen F)

theorem extend_value (hx : r X (objects h N.set)) (f z : M) (hz : r z P.D.group) :
    h.value (P.extend X f) z=h.value f (h.value (P.endo (identity h X)) z) := h.compose_value (P.endo_linear (identity_mem h hx)).func hz

theorem extend_on_space (hx : r X (objects h N.set)) (f z : M) (hz : r z (P.space X)) :
    h.value (P.extend X f) z=h.value f z := (P.extend_value hx f z ((P.space_closed hx).subset _ hz)).trans (congrArg (h.value f) (P.fixes hx hz))

def inverseAction := P.ring.surjective.section_injection.choose

def representative (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (F : P.Linear (X:=X) (Y:=Y) f) : A (N:=N) :=
  ⟨h.value P.inverseAction (P.extend X f),h.value_mem P.ring.surjective.section_injection.choose_spec.1.func (mem_homs.2 (P.extend_linear hx hy F))⟩

theorem act_representative (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (F : P.Linear (X:=X) (Y:=Y) f) :
    P.act (P.representative hx hy F)=P.extend X f := P.ring.surjective.section_injection.choose_spec.2 _ (mem_homs.2 (P.extend_linear hx hy F))

theorem representative_value (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (F : P.Linear (X:=X) (Y:=Y) f) (z : M) (hz : r z (P.space X)) :
    h.value (P.act (P.representative hx hy F)) z=h.value f z := (congrArg (h.value · z) (P.act_representative hx hy F)).trans (P.extend_on_space hx f z hz)

abbrev idem {X : M} (hx : r X (objects h N.set)) := Corner.idem (Coefficients.integer N) hx

theorem representative_corner (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (F : P.Linear (X:=X) (Y:=Y) f) :
    let a := P.representative hx hy F
    (graphAlgebra N).B.op (idem hy) ((graphAlgebra N).B.op a (idem hx))=a := by
  let a := P.representative hx hy F
  apply P.act_inj
  apply h.function_ext (P.act_end _).func (P.act_end _).func
  intro x hx'
  have ix : r (h.value (P.endo (identity h X)) x) (P.space X) := h.mem_image.2 ⟨x,hx',rfl⟩
  have iy : r (h.value f (h.value (P.endo (identity h X)) x)) (P.space Y) := h.value_mem F.func ix
  have eq₁ := P.act_mul (idem hy) ((graphAlgebra N).B.op a (idem hx)) x hx'
  have eq₂ := P.act_mul a (idem hx) x hx'
  rw [eq₁,eq₂]
  change h.value (P.endo (identity h Y)) (h.value (P.act a) (h.value (P.endo (identity h X)) x))=h.value (P.act a) x
  rw [P.representative_value hx hy F _ ix,P.fixes hy iy,P.act_representative hx hy F,P.extend_value hx f x hx']

theorem act_incl (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (v : H (N:=N) X Y) :
    let a := Corner.incl (Coefficients.integer N) hx hy v
    (graphAlgebra N).B.op (idem hy) ((graphAlgebra N).B.op a (idem hx))=a := by
  have e := Corner.incl_proj (Coefficients.integer N) hx hy (Corner.incl (Coefficients.integer N) hx hy v)
  rw [Corner.proj_incl] at e
  exact e.symm

def inducedCode (X : M) (a : A (N:=N)) := h.restrict (P.act a) (P.space X)

theorem induced_linear (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (v : H (N:=N) X Y) :
    P.Linear (X:=X) (Y:=Y) (P.inducedCode X (Corner.incl (Coefficients.integer N) hx hy v)) := by
  let a := Corner.incl (Coefficients.integer N) hx hy v
  apply (P.space_closed hx).restrictMap (P.act_end a)
  intro x hm
  have xm := (P.space_closed hx).subset x hm
  have e := congrArg (fun z => h.value (P.act z) x) (act_incl hx hy v)
  dsimp only at e
  rw [P.act_mul _ _ x xm,P.act_mul _ _ x xm] at e
  exact h.mem_image.2 ⟨_,h.value_mem (P.act_end a).func (h.value_mem (P.act_end (idem hx)).func xm),e⟩

theorem representative_induced (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (v : H (N:=N) X Y) :
    P.representative hx hy (P.induced_linear hx hy v)=Corner.incl (Coefficients.integer N) hx hy v := by
  let a := Corner.incl (Coefficients.integer N) hx hy v
  apply P.act_inj
  rw [P.act_representative]
  apply h.function_ext (P.extend_linear hx hy (P.induced_linear hx hy v)).func (P.act_end _).func
  intro x hx'
  have ix : r (h.value (P.endo (identity h X)) x) (P.space X) := h.mem_image.2 ⟨x,hx',rfl⟩
  have e := congrArg (fun z => h.value (P.act z) x) (act_incl hx hy v)
  dsimp only at e
  rw [P.act_mul _ _ x hx',P.act_mul _ _ x hx'] at e
  let z := h.value (P.act a) (h.value (P.endo (identity h X)) x)
  have zm : r z (P.space Y) := by
    have F := P.induced_linear hx hy v
    have q := h.value_mem F.func ix
    change r (h.value (h.restrict (P.act a) (P.space X)) _) (P.space Y) at q
    rwa [h.restrict_value _ ix] at q
  have ez : h.value (P.endo (identity h Y)) z=h.value (P.act a) x := e
  rw [P.fixes hy zm] at ez
  exact (P.extend_value hx _ x hx').trans ((h.restrict_value _ ix).trans ez)

end
end Cotorsion.GBC.BoundedGraph.GroupRepresentation
