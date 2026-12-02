import WvpCpc.GraphGroups.SmallLifting
import WvpCpc.GraphGroups.Factorization
import WvpCpc.GraphGroups.Extension
import WvpCpc.GraphGroups.ExtensionMono
import Mathlib.CategoryTheory.HomCongr

namespace Cotorsion.CountableGraph
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits FreeAbelianGroup
universe u

variable (G : DirectedGraph.{u} ⥤ ModuleCat.{u} ℤᵐᵒᵖ)
    (η : groupFunctor.{u} ≅ inclusion ⋙ G)
variable {U V W : CountableGraph} {X Y Z : DirectedGraph.{u}}

private noncomputable def output (e : inclusion.obj U ≅ X) : groupFunctor.obj U ≅ G.obj X :=
  η.app U ≪≫ G.mapIso e

private noncomputable def arrows (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y) :
    (U ⟶ V) ≃ (X ⟶ Y) := ((Functor.FullyFaithful.ofFullyFaithful inclusion).homEquiv).trans (e.homCongr d)

private theorem map_arrows (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y) (k : U ⟶ V) :
    G.map (arrows e d k) = (output G η e).homCongr (output G η d) (groupFunctor.map k) := by
  change G.map (e.inv ≫ inclusion.map k ≫ d.hom) =
    (G.map e.inv ≫ η.inv.app U) ≫ groupFunctor.map k ≫ η.hom.app V ≫ G.map d.hom
  have he := η.hom.naturality k
  change groupFunctor.map k ≫ η.hom.app V = η.hom.app U ≫ G.map (inclusion.map k) at he
  simp only [G.map_comp,assoc]
  rw [← assoc (groupFunctor.map k),he,assoc,η.inv_hom_id_app_assoc]

private theorem linearize_arrows (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y)
    (z : FreeAbelianGroup (U ⟶ V)) :
    linearize G X Y (FreeAbelianGroup.map (arrows e d) z) =
      (output G η e).homCongr (output G η d) (linearize groupFunctor U V z) := by
  induction z using FreeAbelianGroup.induction_on with
  | C0 => simp [Iso.homCongr]
  | C1 k =>
    change FreeAbelianGroup.lift G.map _ = (output G η e).homCongr (output G η d) (FreeAbelianGroup.lift groupFunctor.map _)
    rw [FreeAbelianGroup.map_of_apply,FreeAbelianGroup.lift.of,FreeAbelianGroup.lift.of,map_arrows G η]
  | Cn z hz => simp only [map_neg,hz,Iso.homCongr_apply,Preadditive.neg_comp,Preadditive.comp_neg]
  | Cp z v hz hv => simp only [map_add,hz,hv,Iso.homCongr_apply,Preadditive.add_comp,Preadditive.comp_add]

include η in
theorem linearize_bijective_of_iso (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y) :
    Function.Bijective (linearize G X Y) := by
  let a := equivOfEquiv (arrows e d)
  let b := (output G η e).homCongr (output G η d)
  have he (z) : linearize G X Y (a z) = b (linearize groupFunctor U V z) := linearize_arrows G η e d z
  constructor
  · intro z v h
    obtain ⟨z,rfl⟩ := a.surjective z
    obtain ⟨v,rfl⟩ := a.surjective v
    exact congrArg a ((groupFunctor_bijective U V).injective (b.injective ((he z).symm.trans (h.trans (he v)))))
  · intro f
    obtain ⟨v,hv⟩ := (groupFunctor_bijective U V).surjective (b.symm f)
    exact ⟨a v,(he v).trans ((congrArg b hv).trans (b.apply_symm_apply f))⟩

private theorem mono_of_vertexMap_injective (k : X ⟶ Y)
    (hk : Function.Injective (DirectedGraph.vertexMap k)) : Mono k where
  right_cancellation {T} g h eq := by
    apply RelHom.ext
    intro x
    apply hk
    exact congrArg (fun e : T ⟶ Y => DirectedGraph.vertexMap e x) eq

private theorem mono_of_decode (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y) (k : X ⟶ Y) [Mono k] :
    Mono ((arrows e d).symm k) := by
  have hi : inclusion.map ((arrows e d).symm k) = e.hom ≫ k ≫ d.inv := by
    change inclusion.map (inclusion.preimage _) = _
    rw [Functor.map_preimage]
    rfl
  haveI : Mono (inclusion.map ((arrows e d).symm k)) := hi ▸ inferInstance
  exact inclusion.mono_of_mono_map inferInstance

include η in
theorem map_injective_of_iso (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y) (k : X ⟶ Y)
    (hk : Function.Injective (DirectedGraph.vertexMap k)) : Function.Injective (G.map k) := by
  let m := (arrows e d).symm k
  haveI := mono_of_vertexMap_injective k hk
  haveI : Mono m := mono_of_decode e d k
  have eq := map_arrows G η e d m
  dsimp only [m] at eq
  rw [(arrows e d).apply_symm_apply] at eq
  rw [eq]
  exact ((output G η d).toLinearEquiv.injective.comp (groupFunctor_map_injective m)).comp
    (output G η e).symm.toLinearEquiv.injective

private theorem map_code_naturality (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y) (k : X ⟶ Y) :
    groupFunctor.map ((arrows e d).symm k) ≫ (output G η d).hom = (output G η e).hom ≫ G.map k := by
  have he := map_arrows G η e d ((arrows e d).symm k)
  rw [Equiv.apply_symm_apply] at he
  rw [he,Iso.homCongr_apply,Iso.hom_inv_id_assoc]

private theorem transport_lift {A B C D E H : ModuleCat.{u} ℤᵐᵒᵖ}
    (i : A ≅ D) (j : B ≅ E) (l : C ≅ H) (k : B ⟶ C) (k' : E ⟶ H)
    (nat : k ≫ l.hom = j.hom ≫ k') (h : D ⟶ H) (t : A)
    (ht : ∃ x : E, k' x = h (i.hom t))
    (hk : ∀ h' : A ⟶ C, (∃ x : B, k x = h' t) → ∃ g : A ⟶ B, g ≫ k = h') :
    ∃ g : D ⟶ E, g ≫ k' = h := by
  obtain ⟨x,hx⟩ := ht
  let h' := i.hom ≫ h ≫ l.inv
  have he : k (j.toLinearEquiv.symm x) = h' t := by
    apply l.toLinearEquiv.injective
    have eq := congrArg (fun p : B ⟶ H => p.hom (j.toLinearEquiv.symm x)) nat
    change l.toLinearEquiv (k _) = k' (j.toLinearEquiv (j.toLinearEquiv.symm x)) at eq
    change l.toLinearEquiv (k _) = l.toLinearEquiv (l.toLinearEquiv.symm (h (i.hom t)))
    rw [LinearEquiv.apply_symm_apply, hx] at eq
    rw [LinearEquiv.apply_symm_apply]
    exact eq
  obtain ⟨g,hg⟩ := hk h' ⟨_,he⟩
  refine ⟨i.inv ≫ g ≫ j.hom,?_⟩
  rw [assoc,assoc,← nat,← assoc g,hg]
  simp [h',assoc]

theorem lifts_of_iso (e : inclusion.obj U ≅ X) (d : inclusion.obj V ≅ Y) (c : inclusion.obj W ≅ Z)
    (k : X ⟶ Y) (hk : Function.Injective (DirectedGraph.vertexMap k)) (h : G.obj Z ⟶ G.obj Y)
    (ht : ∃ x, G.map k x = h ((output G η c).hom (idElement W))) :
    ∃ l : G.obj Z ⟶ G.obj X, l ≫ G.map k = h := by
  let m := (arrows e d).symm k
  haveI := mono_of_vertexMap_injective k hk
  haveI : Mono m := mono_of_decode e d k
  exact transport_lift (output G η c) (output G η e) (output G η d) (groupFunctor.map m)
    (G.map k) (map_code_naturality G η e d k) h (idElement W) ht
    (fun h' hq => lift_of_idElement m h' hq)

include η in
theorem map_injective_countable {X Y : DirectedGraph.{u}} (hX : Countable X.Vertex) (hY : Countable Y.Vertex)
    (k : X ⟶ Y) (hk : Function.Injective (DirectedGraph.vertexMap k)) : Function.Injective (G.map k) := by
  letI := hX
  letI := hY
  obtain ⟨U,⟨e⟩⟩ := exists_iso X
  obtain ⟨V,⟨d⟩⟩ := exists_iso Y
  exact map_injective_of_iso G η e d k hk

include η in
theorem almostFull_of_extension
    (hc : ∀ X : DirectedGraph.{u}, IsColimit (G.mapCocone X.countableCocone))
    (hinj : ∀ {X Y : DirectedGraph.{u}} (k : X ⟶ Y), Function.Injective (DirectedGraph.vertexMap k) →
      Function.Injective (G.map k)) : AlmostFull G := by
  apply almostFull_of_countable_pairs G hc
  · intro Y i
    exact (ModuleCat.mono_iff_injective _).mpr (hinj _ Subtype.val_injective)
  · intro X Y hX h
    letI := hX
    obtain ⟨W,⟨c⟩⟩ := exists_iso X
    apply factors_countable_of_lifts G (fun T => countableStages_jointly_surjective G T (hc T)) hinj
      X ((output G η c).hom (idElement W)) _ Y h
    intro P Q hP hQ k hk a ha
    letI := hP
    letI := hQ
    obtain ⟨U,⟨e⟩⟩ := exists_iso P
    obtain ⟨V,⟨d⟩⟩ := exists_iso Q
    exact lifts_of_iso G η e d c k hk a ha
  · intro X Y hX hY
    letI := hX
    letI := hY
    obtain ⟨U,⟨e⟩⟩ := exists_iso X
    obtain ⟨V,⟨d⟩⟩ := exists_iso Y
    exact linearize_bijective_of_iso G η e d

/-- The graph realization of Przeździecki, Theorem 3.14. -/
theorem graphFunctor_almostFull : AlmostFull (extension groupFunctor.{u}) := by
  let G := extension groupFunctor.{u}
  let η := extensionIso groupFunctor.{u}
  exact almostFull_of_extension G η (extensionIsColimit groupFunctor)
    (fun f hf => map_injective_of_countable G (extensionIsColimit groupFunctor)
      (fun hu hv k hk => map_injective_countable G η hu hv k hk) f hf)

end Cotorsion.CountableGraph

namespace Cotorsion
universe u

/-- Theorem 1.1, (3) ⇒ (1), relative to the ordinal and module universe u. -/
theorem theorem_1_1_three_implies_one (h : AbelianTowerHasSection.{u}) : WeakVopenka.{u} :=
  weakVopenka_of_abelianTowerHasSection _ CountableGraph.graphFunctor_almostFull h

end Cotorsion
