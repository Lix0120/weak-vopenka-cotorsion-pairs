import WvpCpc.GBC.TriangularRing

namespace Cotorsion.GBC.InternalModule.TriangularRing
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} (A : RingAxioms h R)
local notation "T" => Triangular A.Elements
local notation "code" => encode (h:=h) (Subtype.val : A.Elements → M)

theorem encode_injective : Function.Injective (code : T → M) := by
  intro x y e
  have eqn (i : Fin 5) : (entries x i).1=(entries y i).1 :=
    (h.tupleEntry_code _ i).symm.trans ((congrArg (h.tupleEntry i) e).trans (h.tupleEntry_code _ i))
  exact Triangular.ext (Subtype.ext (eqn 0)) (Subtype.ext (eqn 1)) (Subtype.ext (eqn 2)) (Subtype.ext (eqn 3)) (Subtype.ext (eqn 4))

def matrixEquiv : T ≃+* (ring_axioms A).Elements := by
  let f (a : T) : (ring_axioms A).Elements := ⟨code a,(mem_carrier A).2 ⟨_,rfl⟩⟩
  let e := Equiv.ofBijective f ⟨fun _ _ eq => encode_injective A (congrArg Subtype.val eq),fun x => by
    obtain ⟨y,eq⟩ := (mem_carrier A).1 x.2
    exact ⟨y,Subtype.ext eq.symm⟩⟩
  exact {e with
    map_mul' := fun x y => Subtype.ext (encode_mul A x y).symm
    map_add' := fun x y => Subtype.ext (encode_add A x y).symm}

/-- The ordinary quotient of the upper triangular matrices on the elements of R
is the ring of elements of the material triangular ring. -/
def quotientEquiv :
    (Triangular.upper A.Elements ⧸ RingHom.ker (Triangular.forgetCorner A.Elements)) ≃+* (ring_axioms A).Elements :=
  (Triangular.quotientEquiv A.Elements).trans (matrixEquiv A)

end
end Cotorsion.GBC.InternalModule.TriangularRing
