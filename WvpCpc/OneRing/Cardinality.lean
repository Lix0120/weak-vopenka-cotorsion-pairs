import WvpCpc.OneRing.Stages
import WvpCpc.Precover
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace Cotorsion.OneRing
open CategoryTheory Cardinal Set Opposite Order
universe u
variable {κ : Cardinal.{u}}

theorem vertex_card_le (hκ : ℵ₀ ≤ κ) (X : DirectedGraph.{u}) : #X.Vertex ≤ #(M κ X) := by
  let s (x : X.Vertex) : SmallSets κ X.Vertex := ⟨{x},by simpa using (Cardinal.one_le_aleph0.trans hκ)⟩
  let f (x : X.Vertex) : Keys (injections κ X) := ⟨Stage.rep X (s x),Stage.embed X (s x)⟩
  have hr (x : X.Vertex) : Set.range (DirectedGraph.vertexMap (f x).2.val) = {x} := Stage.range_embed X (s x)
  have hi : Function.Injective f := by
    intro x y eq
    apply Set.singleton_injective
    exact (hr x).symm.trans ((congrArg (fun v : Keys (injections κ X) =>
      Set.range (DirectedGraph.vertexMap v.2.val)) eq).trans (hr y))
  exact Cardinal.mk_le_of_injective ((Finsupp.single_left_injective (α := Keys (injections κ X))
    (one_ne_zero : (1 : k) ≠ 0)).comp hi)

abbrev PrecoverKbar (κ : Cardinal.{u}) : Prop :=
  ∀ (A B : ModuleCat.{u} (R κ)ᵐᵒᵖ → Prop), IsCotorsionPair A B →
    ∃ (P : ModuleCat.{u} (R κ)ᵐᵒᵖ) (p : P ⟶ kbar κ), IsPrecover A p

namespace GraphTower
variable (T : GraphTower κ)

noncomputable def kerι (i : Ordinal.{u}) : T.K i ⟶ T.E i :=
  ModuleCat.ofHom (LinearMap.ker (T.ε i).hom).subtype

@[simp] theorem kerι_ε (i : Ordinal.{u}) : T.kerι i ≫ T.ε i = 0 := by
  ext x
  exact x.prop

theorem shortExact (i : Ordinal.{u}) : (ShortComplex.mk (T.kerι i) (T.ε i) (T.kerι_ε i)).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact Submodule.range_subtype _
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr (T.ε_surj i)

theorem not_precover (hκ : ℵ₀ ≤ κ)
    (orth : ∀ i j : Ordinal.{u}, ExtOrth (M κ (T.obj j)) (T.K i))
    (zero : ∀ (i : Ordinal.{u}) (g : M κ (T.obj i) ⟶ T.K i), g = 0) : ¬ PrecoverKbar κ := by
  intro hp
  let D := fun Y : ModuleCat.{u} (R κ)ᵐᵒᵖ => ∃ i, Y = T.K i
  let A := fun X : ModuleCat.{u} (R κ)ᵐᵒᵖ => ∀ Y, D Y → ExtOrth X Y
  obtain ⟨P,p,hP,liftP⟩ := hp A _ (leftOrthogonal_pair D)
  have bound (i : Ordinal.{u}) : #(T.obj i).Vertex ≤ #P := by
    have hm : A (M κ (T.obj i)) := by rintro _ ⟨j,rfl⟩; exact orth j i
    obtain ⟨a,ha⟩ := liftP _ hm (T.uMap i)
    obtain ⟨b,hb⟩ := ExtOrth.lift (hP (T.K i) ⟨i,rfl⟩) (T.kerι i) (T.ε i) (T.kerι_ε i) (T.shortExact i) p
    let d := a ≫ b - T.ι i
    have hd : d ≫ T.ε i = 0 := by simp [d,Category.assoc,hb,ha,T.ι_ε]
    let l : M κ (T.obj i) ⟶ T.K i := ModuleCat.ofHom
      (d.hom.codRestrict (LinearMap.ker (T.ε i).hom) (fun x => DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hd) x))
    have hz : d = 0 := by
      calc d = l ≫ T.kerι i := rfl
           _ = 0 := by rw [zero i l,Limits.zero_comp]
    have hinj : Function.Injective a := by
      intro x y he
      apply T.ι_injective i
      have he' : a ≫ b = T.ι i := sub_eq_zero.mp hz
      rw [← he']
      exact congrArg b he
    exact (vertex_card_le hκ _).trans (Cardinal.mk_le_of_injective hinj)
  let i := succ (#P).ord
  have lower : i ≤ (#(T.obj i).Vertex).ord := (Cardinal.ord_strictMono.comp T.mono_card).le_apply
  exact (not_le_of_gt (lt_succ (#P).ord)) (lower.trans (Cardinal.ord_le_ord.mpr (bound i)))

end GraphTower
end Cotorsion.OneRing
