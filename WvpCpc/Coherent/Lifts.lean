import WvpCpc.Coherent.Evaluation

namespace Cotorsion.Coherent
open CategoryTheory LinearMap
universe u
variable {A : Type u} [Ring A] {J I : Type u} [AddCommGroup J] [Module A J]
noncomputable section

abbrev Copower (A J I : Type u) [Ring A] [AddCommGroup J] := I →₀ (A × J)

def freeInCopower (i : I) : FreeSummand (A := A) (Copower A J I) where
  incl := (Finsupp.lsingle i).comp (LinearMap.inl A A J)
  proj := (LinearMap.fst A A J).comp (Finsupp.lapply i)
  split := LinearMap.ext fun _ => by simp

def fromScalar {X : ModuleCat.{u} A} (x : X) : A →ₗ[A] X where
  toFun a := a • x
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

theorem phiMap_surjective {X Y : ModuleCat.{u} A} (q : X ⟶ Y) (hq : Function.Surjective q)
    (hz : ∀ g : ModuleCat.of A J ⟶ Y, g = 0) :
    Function.Surjective (phiMap (Copower A J I) q) := by
  intro f
  let b (i : I) := (hom _ _ f).comp (Finsupp.lsingle i : (A × J) →ₗ[A] Copower A J I)
  choose y hy using fun i : I => hq (b i (1,0))
  let a (i : I) := (fromScalar (y i)).comp (LinearMap.fst A A J)
  refine ⟨(Finsupp.lsum ℤ a : Copower A J I →ₗ[A] X),?_⟩
  apply Finsupp.lhom_ext
  intro i x
  rcases x with ⟨c,z⟩
  change q ((Finsupp.lsum ℤ a) (Finsupp.single i (c,z))) = (b i) (c,z)
  rw [Finsupp.lsum_single]
  have he := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hz (ModuleCat.ofHom ((b i).comp (LinearMap.inr A A J))))) z
  change b i (0,z) = 0 at he
  have hcz : (c,z) = c • ((1,0) : A × J) + (0,z) := by simp
  change q (c • y i) = _
  rw [q.hom.map_smul,hy,hcz,(b i).map_add,(b i).map_smul,he,add_zero]

variable (G : Type u) [AddCommGroup G] [Module A G]

theorem phi_shortExact {K E N : ModuleCat.{u} A} (l : K ⟶ E) (q : E ⟶ N) (w : l ≫ q = 0)
    (hs : (ShortComplex.mk l q w).ShortExact) (hq : Function.Surjective (phiMap G q)) :
    ∃ w' : phiMap G l ≫ phiMap G q = 0, (ShortComplex.mk (phiMap G l) (phiMap G q) w').ShortExact := by
  letI : Mono (ShortComplex.mk l q w).f := hs.mono_f
  have z : phiMap G l ≫ phiMap G q = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp w) (hom G K f x)
  refine ⟨z, ShortComplex.ShortExact.mk' ?_ ?_ ((ModuleCat.epi_iff_surjective _).mpr hq)⟩
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp z) a
    · intro t ht
      let f : ModuleCat.of A G ⟶ E := ModuleCat.ofHom (hom G E t)
      have h : f ≫ q = 0 := ModuleCat.hom_ext (LinearMap.ext fun x => congrArg (fun v : phiObj G N => hom G N v x) (show phiMap G q t = 0 from ht))
      exact ⟨(hs.exact.lift f h).hom,ModuleCat.hom_ext_iff.mp (hs.exact.lift_f f h)⟩
  · exact (ModuleCat.mono_iff_injective _).mpr (phiMap_injective G l hs.moduleCat_injective_f)

end
end Cotorsion.Coherent
