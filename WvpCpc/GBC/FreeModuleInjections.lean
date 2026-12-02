import WvpCpc.GBC.FreeModuleFunctor
import WvpCpc.GBC.WilsonRepresentatives

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (k : Coefficients h)
noncomputable section
open scoped Classical

/-- Over a nonzero internal ring, distinct indices give distinct basis vectors of the free module. -/
theorem basis_inj {I x y : M} (nz : k.one ≠ k.zero) (hx : r x I) (e : basis k I x = basis k I y) : x = y := by
  by_contra ne
  have v := congrArg (fun f => h.value f x) e
  exact nz (by simpa only [basis_val k hx,ite_true,Ne.symm ne,ite_false] using v)

/-- An injection of sets induces an injection of the internal free modules, including the empty basis. -/
theorem map_injection {I J f : M} (ff : Injection h I J f) :
    Injection h (coefficients k I) (coefficients k J) (map k I J f) := by
  let F := h.value f
  have cf : h.ClassMap F := (h.classMap_const f).apply h h.classMap_id
  obtain ⟨u,cu,inv⟩ := ModelOps.partial_inverse h cf I
  let back (y : M) := if r (u y) I then basis k I (u y) else zero k I
  have cb : h.ClassMap back := Model.ClassMap.ite h (cu.membership h (h.classMap_const I))
    (basis_class k (h.classMap_const I) cu) (h.classMap_const _)
  obtain ⟨_,b,fb,vb,_⟩ := cb.onSet h J
  have bf : IsFunction r J (coefficients k I) b := h.IsFunction_of_values fb (fun y hy => by
    rw [vb y hy]
    unfold back
    split_ifs with mem
    · exact basis_mem k mem
    · exact zero_mem k I)
  let g := lift k J (fields k I) b
  have G := lift_spec k (module k I) bf
  have H := map_linear k ff.func
  have GF := H.compose h (module k I) G.1
  have id := Linear.identity h _ (module k I)
  have eq (i : Point (r := r) I) : h.value (h.compose (map k I J f) g) (basisVector k i).1 =
      h.value (h.identity (coefficients k I)) (basisVector k i).1 := by
    let y := F i.1
    have iy := inv y ⟨i.1,i.2,rfl⟩
    have ui := ff.inj _ iy.1 _ i.2 iy.2
    rw [h.compose_value H.func (basisVector k i).2,h.identity_value (basisVector k i).2]
    change h.value g (h.value (map k I J f) (basis k I i.1)) = basis k I i.1
    rw [map_basis k ff.func i.2,G.2 _ (h.value_mem ff.func i.2),vb _ (h.value_mem ff.func i.2)]
    change back y = _
    exact (if_pos iy.1).trans (congrArg (basis k I) ui)
  have gf (x : M) (hx : r x (coefficients k I)) : h.value g (h.value (map k I J f) x) = x := by
    have v := linear_eq_of_support k (module k I) GF id ⟨x,hx⟩ (fun i _ => eq i)
    change h.value (h.compose (map k I J f) g) x = h.value (h.identity (coefficients k I)) x at v
    simpa only [h.compose_value H.func hx,h.identity_value hx] using v
  exact ⟨H.func,fun x hx y hy e => (gf x hx).symm.trans ((congrArg (h.value g) e).trans (gf y hy))⟩

end
end Cotorsion.GBC.InternalModule.FreeModule
