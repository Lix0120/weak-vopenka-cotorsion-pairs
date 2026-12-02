import WvpCpc.GBC.PointedModule

namespace Cotorsion.GBC.InternalModule.PointedRightAction
open FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
variable {S : MaterialMonoidWithZero h} {P Q : PointedRightAction S}
noncomputable section

/-- Equivariance on generators determines linearity over the contracted monoid ring. -/
theorem Extension.linear_of_basis (E : P.Extension N) (F : Q.Extension N) (A : ContractedMonoidRing.Algebra N S)
    {g : M} (G : Linear h N.carrier (FreeModule.fields N P.basis) (FreeModule.fields N Q.basis) g)
    (comm : ∀ i : Point (r:=r) S.basis, ∀ x : Point (r:=r) P.basis,
      mapOfCode N G (E.B.op (basisVector N i) (basisVector N x)) = F.B.op (basisVector N i) (mapOfCode N G (basisVector N x))) :
    Linear h (A.fields 0) E.fields F.fields g := by
  let L := mapOfCode N G
  have cL := coded_mapOfCode N G
  have all (a : ContractedMonoidRing.V N S) (x : Vector N P.basis) : L (E.B.op a x) = F.B.op a (L x) := by
    apply LinearMap.congr_fun ((cL.comp N (E.B.left x)).ext N (F.B.left (L x)) ?_) a
    intro i
    exact LinearMap.congr_fun ((cL.comp N (E.B.right (basisVector N i))).ext N ((F.B.right (basisVector N i)).comp N cL) (comm i)) x
  refine ⟨G.func,G.map_add,fun a ha x hx => ?_⟩
  let d : ContractedMonoidRing.V N S := ⟨a,ha⟩
  let v : Vector N P.basis := ⟨x,hx⟩
  exact (congrArg (h.value g) (E.B.value d v)).trans ((congrArg Subtype.val (all d v)).trans (F.B.value d (L v)).symm)

/-- An internal equivariant map of pointed sets induces a homomorphism of the contracted modules. -/
theorem induced_map (E : P.Extension N) (F : Q.Extension N) (A : ContractedMonoidRing.Algebra N S)
    {f : M} (ff : IsFunction r P.carrier Q.carrier f) (fz : h.value f P.zero = Q.zero)
    (equivariant : ∀ s, r s S.carrier → ∀ x, r x P.carrier → h.value f (P.act s x) = Q.act s (h.value f x)) :
    ∃ g, Linear h (A.fields 0) E.fields F.fields g ∧
      ∀ x, (hx : r x P.carrier) → h.value g (P.vector N x hx).1 = (Q.vector N (h.value f x) (h.value_mem ff hx)).1 := by
  let c := ((h.classMap_const f).apply h h.classMap_id).comp h (Q.elem_class N)
  obtain ⟨_,t,ft,ev,_⟩ := c.onSet h P.basis
  have val (x : Point (r:=r) P.basis) : h.value t x.1 = Q.elem N (h.value f x.1) := ev _ x.2
  have ft' := h.IsFunction_of_values ft (fun x hx => val ⟨x,hx⟩ ▸ Q.elem_mem N (h.value_mem ff ((P.nonzero _).1 hx).1))
  let g := lift N P.basis (FreeModule.fields N Q.basis) t
  have G := lift_spec N (FreeModule.module N Q.basis) ft'
  let L := mapOfCode N G.1
  have onPt (x : M) (hx : r x P.carrier) : L (P.vector N x hx) = Q.vector N (h.value f x) (h.value_mem ff hx) := by
    by_cases e : x=P.zero
    · subst x
      apply Subtype.ext
      rw [P.vector_zero,map_zero]
      exact (show Q.elem N (h.value f P.zero) = FreeModule.zero N Q.basis from fz ▸ if_pos rfl).symm
    · let u : Point (r:=r) P.basis := ⟨x,(P.nonzero _).2 ⟨hx,e⟩⟩
      rw [P.vector_basis N u hx]
      exact Subtype.ext ((G.2 _ u.2).trans (val u))
  refine ⟨g,E.linear_of_basis N F A G.1 (fun i x => ?_),fun x hx => congrArg Subtype.val (onPt x hx)⟩
  have hi := ((S.nonzero _).1 i.2).1
  have hx := ((P.nonzero _).1 x.2).1
  change L (E.B.op (basisVector N i) (basisVector N x)) = F.B.op (basisVector N i) (L (basisVector N x))
  rw [← ContractedMonoidRing.vector_basis N S i hi,← P.vector_basis N x hx,E.on_action,onPt,onPt,F.on_action]
  exact Subtype.ext (congrArg (Q.elem N) (equivariant _ hi _ hx))

end
end Cotorsion.GBC.InternalModule.PointedRightAction
