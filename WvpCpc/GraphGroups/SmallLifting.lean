import WvpCpc.GraphGroups.Coordinates

namespace Cotorsion.CountableGraph
open CategoryTheory CategoryTheory.Category FreeAbelianGroup
universe u

private noncomputable def atId (X Y : CountableGraph) :
    (groupFunctor.{u}.obj X ⟶ groupFunctor.obj Y) →+ (groupFunctor.obj Y) where
  toFun h := h (idElement X)
  map_add' _ _ := rfl
  map_zero' := rfl

private noncomputable def coefficients (X Y : CountableGraph) :
    FreeAbelianGroup (X ⟶ Y) →+ (Incoming Y →₀ ℤ_[2]) :=
  (Finsupp.mapDomain.addMonoidHom (Sigma.mk (β := fun U : CountableGraph => U ⟶ Y) X)).comp
    ((Finsupp.mapRange.addMonoidHom (Int.castRingHom ℤ_[2]).toAddMonoidHom).comp toFinsupp)

private theorem coordinates_atId (X Y : CountableGraph) (z : FreeAbelianGroup (X ⟶ Y)) :
    coordinates Y (linearize groupFunctor.{u} X Y z (idElement X)) = coefficients X Y z := by
  have he : (coordinates Y).comp ((atId.{u} X Y).comp (linearize groupFunctor X Y)) = coefficients X Y := by
    apply FreeAbelianGroup.lift.ext
    intro f
    change coordinates Y ((FreeAbelianGroup.lift groupFunctor.map) (of f) (idElement X)) = _
    rw [FreeAbelianGroup.lift.of,coordinates_map,coordinates_idElement,Finsupp.mapDomain_single]
    simp [coefficients,Finsupp.mapDomain_single,Finsupp.mapRange_single,post]
  exact DFunLike.congr_fun he z

private theorem coefficients_apply (X Y : CountableGraph) (z : FreeAbelianGroup (X ⟶ Y)) (f : X ⟶ Y) :
    coefficients X Y z ⟨X,f⟩ = (toFinsupp z f : ℤ_[2]) := by
  let h := (Finsupp.mapRange.addMonoidHom (Int.castRingHom ℤ_[2]).toAddMonoidHom) (toFinsupp z)
  change h.mapDomain (Sigma.mk (β := fun U : CountableGraph => U ⟶ Y) X) (Sigma.mk X f) = h f
  exact Finsupp.mapDomain_apply' (f := Sigma.mk (β := fun U : CountableGraph => U ⟶ Y) X) Set.univ h (fun _ _ => trivial) sigma_mk_injective.injOn (Set.mem_univ _)

/-- The map represented by a linear combination of graph morphisms is determined by its value at idₓ. -/
theorem hom_ext_idElement {X Y : CountableGraph} (g h : groupFunctor.{u}.obj X ⟶ groupFunctor.obj Y)
    (e : g (idElement X) = h (idElement X)) : g = h := by
  obtain ⟨z,rfl⟩ := (groupFunctor_bijective X Y).surjective g
  obtain ⟨v,rfl⟩ := (groupFunctor_bijective X Y).surjective h
  apply congrArg (linearize groupFunctor X Y)
  apply (equivFinsupp _).injective
  ext f
  apply Int.cast_injective (α := ℤ_[2])
  change ((toFinsupp z f : ℤ) : ℤ_[2]) = ((toFinsupp v f : ℤ) : ℤ_[2])
  rw [← coefficients_apply X Y z f,← coefficients_apply X Y v f,← coordinates_atId,← coordinates_atId,e]

private theorem post_free {W U V : CountableGraph} (k : U ⟶ V) (s : FreeAbelianGroup (W ⟶ U)) :
    linearize groupFunctor.{u} W U s ≫ groupFunctor.map k =
    linearize groupFunctor W V (FreeAbelianGroup.map (fun f => f ≫ k) s) := by
  have h : (Preadditive.rightComp _ (groupFunctor.{u}.map k)).comp (linearize groupFunctor W U) =
      (linearize groupFunctor W V).comp (FreeAbelianGroup.map (fun f => f ≫ k)) := by
    apply FreeAbelianGroup.lift.ext
    intro f
    simp [linearize,Preadditive.rightComp]
  exact DFunLike.congr_fun h s

private theorem toFinsupp_map' {X Y : Type*} (f : X → Y) (s : FreeAbelianGroup X) :
    toFinsupp (FreeAbelianGroup.map f s) = (toFinsupp s).mapDomain f := by
  have e : toFinsupp.comp (FreeAbelianGroup.map f) = (Finsupp.mapDomain.addMonoidHom f).comp toFinsupp := by
    apply FreeAbelianGroup.lift.ext
    intro x
    simp [Finsupp.mapDomain_single]
  exact DFunLike.congr_fun e s

/-- Przeździecki, Lemma 3.9. A map whose value at id_W lifts through an inclusion
of countable graphs lifts through that inclusion. -/
theorem lift_of_idElement {U V W : CountableGraph} (k : U ⟶ V) [Mono k]
    (h : groupFunctor.{u}.obj W ⟶ groupFunctor.obj V)
    (ht : ∃ x, groupFunctor.map k x = h (idElement W)) :
    ∃ l : groupFunctor.obj W ⟶ groupFunctor.obj U, l ≫ groupFunctor.map k = h := by
  classical
  obtain ⟨z,rfl⟩ := (groupFunctor_bijective W V).surjective h
  obtain ⟨x,hx⟩ := ht
  let g := fun f : W ⟶ U => f ≫ k
  have hg : Function.Injective g := fun _ _ e => (cancel_mono k).mp e
  have hs : ↑(toFinsupp z).support ⊆ Set.range g := by
    intro f hf
    by_contra e
    have hn : (Sigma.mk W f : Incoming V) ∉ Set.range (post k) := by
      rintro ⟨⟨T,m⟩,eq⟩
      obtain rfl : T = W := congrArg Sigma.fst eq
      exact e ⟨m,sigma_mk_injective (β := fun V' : CountableGraph => V' ⟶ V) eq⟩
    have h0 := Finsupp.mapDomain_notin_range (f := post k) (coordinates U x) (⟨W,f⟩ : Incoming V) hn
    rw [← coordinates_map,hx,coordinates_atId,coefficients_apply] at h0
    exact (Finsupp.mem_support_iff.mp hf) (Int.cast_injective (α := ℤ_[2]) (h0.trans Int.cast_zero.symm))
  let v := (toFinsupp z).comapDomain g hg.injOn
  let s := Finsupp.toFreeAbelianGroup v
  have he : FreeAbelianGroup.map g s = z := by
    apply (equivFinsupp _).injective
    change toFinsupp (FreeAbelianGroup.map g s) = toFinsupp z
    rw [toFinsupp_map',show toFinsupp s = v from toFinsupp_toFreeAbelianGroup _]
    exact Finsupp.mapDomain_comapDomain g hg _ hs
  exact ⟨linearize groupFunctor W U s,(post_free k s).trans (congrArg (linearize groupFunctor W V) he)⟩

end Cotorsion.CountableGraph
