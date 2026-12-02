import WvpCpc.GBC.CoherentEndHom
import WvpCpc.GBC.CoherentRegular

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G Y : Fields M}

private theorem bin_ext {D B f g : M} (F : IsFunction r D (h.functions D B) f)
    (K : IsFunction r D (h.functions D B) g)
    (eqn : ∀ s, r s D → ∀ t, r t D → h.bin f s t=h.bin g s t) : f=g :=
  h.function_ext F K (fun s ms => h.function_ext (h.mem_functions.1 (h.value_mem F ms))
    (h.mem_functions.1 (h.value_mem K ms)) (eqn s ms))

private theorem phi_scalar (A : RightModule h R G) :
    phi (h:=h) R G G 3=rightRegular h (ring (h:=h) R G) 3 := by
  let S := ring (h:=h) R G
  let E := endSet (h:=h) R G
  have F : IsFunction r E (h.functions E E) (phi (h:=h) R G G 3) := (phi_module A A).smul_func
  have K : IsFunction r E (h.functions E E) (rightRegular h S 3) := (rightRegular_module h (ring_axioms A)).smul_func
  apply bin_ext F K
  intro s ms t mt
  have one : h.bin (phi (h:=h) R G G 3) s t=h.compose s t := action_eq (E:=E) (H:=E) ms mt
  have two : h.bin (S 4) t s=h.compose s t := multiplication_eq (E:=E) mt ms
  exact one.trans (two.symm.trans (rightRegular_mul h (R:=S) ms mt).symm)

theorem phi_self (A : RightModule h R G) :
    phi (h:=h) R G G=rightRegular h (ring (h:=h) R G) := by
  let S := ring (h:=h) R G
  exact congrArg (fun a : M => ![S 0,S 1,S 3,a]) (phi_scalar A)

end
end Cotorsion.GBC.InternalModule.CoherentEnd
