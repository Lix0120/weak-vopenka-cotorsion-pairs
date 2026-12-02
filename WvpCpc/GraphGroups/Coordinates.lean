import WvpCpc.GraphGroups.CountableFunctor

namespace Cotorsion.CountableGraph
open CategoryTheory CategoryTheory.Category FreeAbelianGroup
open CategoryRing Classical
universe u

abbrev Incoming (X : CountableGraph) := Σ U : CountableGraph, U ⟶ X

def incomingArrow {X : CountableGraph} (g : Incoming X) : Option (CategoryRing.Arrow CountableGraph) :=
  some ⟨g.1,X,g.2⟩

theorem incomingArrow_injective (X : CountableGraph) : Function.Injective (incomingArrow (X := X)) := by
  rintro ⟨U,f⟩ ⟨V,g⟩ h
  injection h with e
  cases e
  rfl

def post {X Y : CountableGraph} (f : X ⟶ Y) (a : Incoming X) : Incoming Y := ⟨a.1,a.2 ≫ f⟩

theorem post_injective {X Y : CountableGraph} (f : X ⟶ Y) [Mono f] : Function.Injective (post f) := by
  rintro ⟨U,g⟩ ⟨V,h⟩ e
  obtain rfl : U = V := congrArg Sigma.fst e
  change (Sigma.mk (β := fun V : CountableGraph => V ⟶ Y) U (g ≫ f)) = ⟨U,h ≫ f⟩ at e
  have egh : g ≫ f = h ≫ f := sigma_mk_injective (β := fun V : CountableGraph => V ⟶ Y) e
  have eh : g = h := (cancel_mono f).mp egh
  rw [eh]

private noncomputable def column {X Y : CountableGraph} (f : X ⟶ Y) :
    Option (CategoryRing.Arrow CountableGraph) → Option (Incoming Y)
  | none => some ⟨X,f⟩
  | some g => if h : g.tgt = X then some ⟨g.src,g.hom ≫ eqToHom h ≫ f⟩ else none

private noncomputable def project {K : Type*} [AddCommGroup K] {X Y : CountableGraph} (f : X ⟶ Y) :
    (Option (CategoryRing.Arrow CountableGraph) →₀ K) →+ (Incoming Y →₀ K) :=
  Finsupp.liftAddHom fun i => match column f i with
    | none => 0
    | some g => Finsupp.singleAddHom g

private theorem project_single {K : Type*} [AddCommGroup K] {X Y : CountableGraph} (f : X ⟶ Y)
    (i : Option (CategoryRing.Arrow CountableGraph)) (v : K) :
    project f (Finsupp.single i v) = ((column f i).elim 0 (fun g => Finsupp.single g v)) := by
  rw [project,Finsupp.liftAddHom_apply_single]
  cases h : column f i <;> rfl

private theorem project_post {K : Type*} [AddCommGroup K] {X Y : CountableGraph}
    (f : X ⟶ Y) (x : Incoming X →₀ K) :
    project f (x.mapDomain incomingArrow) = x.mapDomain (post f) := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [Finsupp.mapDomain_add,map_add,hx,hy]
  | hsingle i v =>
    classical
    rw [Finsupp.mapDomain_single,project_single,Finsupp.mapDomain_single]
    simp [column,incomingArrow,post]

private theorem repr_generator (g : CategoryRing.Arrow CountableGraph) :
    basis.repr (generator g) = Finsupp.single (some g) 1 := by
  change FreeAbelianGroup.toFinsupp ((additiveEquiv CountableGraph).symm (generator g)) = _
  rw [← additiveEquiv_some,(additiveEquiv CountableGraph).symm_apply_apply]
  simp

private theorem repr_one : basis.repr 1 = Finsupp.single none 1 := by
  change FreeAbelianGroup.toFinsupp ((additiveEquiv CountableGraph).symm 1) = _
  rw [← additiveEquiv_none,(additiveEquiv CountableGraph).symm_apply_apply]
  simp

private noncomputable def matrix (a : ring CountableGraph) : (Option (CategoryRing.Arrow CountableGraph) →₀ ℤ) →+
    (Option (CategoryRing.Arrow CountableGraph) →₀ ℤ) :=
  basis.repr.toLinearMap.toAddMonoidHom.comp ((AddMonoidHom.mulLeft a).comp
    basis.repr.symm.toLinearMap.toAddMonoidHom)

private theorem matrix_column {X Y : CountableGraph} (f : X ⟶ Y) (i : Option (CategoryRing.Arrow CountableGraph)) :
    matrix (elem f) (Finsupp.single i 1) =
      ((column f i).elim 0 fun g => Finsupp.single (incomingArrow g) 1) := by
  classical
  change basis.repr (elem f * basis.repr.symm (Finsupp.single i 1)) = _
  cases i with
  | none => rw [← repr_one,LinearEquiv.symm_apply_apply,mul_one,repr_generator]; rfl
  | some g =>
    rw [← repr_generator g,LinearEquiv.symm_apply_apply,generator_mul]
    by_cases h : g.tgt = X
    · simp [h,repr_generator,column,incomingArrow,CategoryRing.Arrow.comp]
    · simp [h,column]

private theorem matrix_apply {K : Type*} [AddCommGroup K] {X Y : CountableGraph} (f : X ⟶ Y)
    (x : Option (CategoryRing.Arrow CountableGraph) →₀ K) :
    IntegerMatrix.apply (matrix (elem f)) x = (project f x).mapDomain incomingArrow := by
  induction x using Finsupp.induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp only [map_add,hx,hy,Finsupp.mapDomain_add]
  | hsingle i v =>
    rw [IntegerMatrix.apply_single,matrix_column,project_single]
    cases h : column f i <;> simp [Finsupp.mapRange_single,Finsupp.mapDomain_single]

private theorem action_coords {X Y : CountableGraph} (f : X ⟶ Y) (x : M) :
    CornerGroup.coordinates basis parameters (CornerGroup.action basis parameters (elem f) x) =
      (project f (CornerGroup.coordinates basis parameters x)).mapDomain incomingArrow :=
  (show CornerGroup.coordinates basis parameters (CornerGroup.action basis parameters (elem f) x) = IntegerMatrix.apply (matrix (elem f)) (CornerGroup.coordinates basis parameters x)
    from Finsupp.ext fun _ => rfl).trans (matrix_apply f _)

/-- The 2-adic coefficients of a member of eₓM. -/
noncomputable def coordinates (X : CountableGraph) : groupFunctor.{u}.obj X →+ (Incoming X →₀ ℤ_[2]) :=
  (project (𝟙 X)).comp ((CornerGroup.coordinates basis parameters).comp {
    toFun (z : groupFunctor.{u}.obj X) := z.1.down
    map_zero' := rfl
    map_add' _ _ := rfl })

private theorem realize_apply (a : ring CountableGraph) (x : module.{u}) :
    ((realization a).hom x).down = CornerGroup.action basis parameters a x.down := rfl

private theorem fixed (X : CountableGraph) (x : groupFunctor.{u}.obj X) :
    CornerGroup.action basis parameters (idem X) x.1.down = x.1.down := by
  obtain ⟨v,hv⟩ := x.2
  have e := congrArg (fun m : End module.{u} => (m.hom v).down)
    (show realization (idem X) * realization (idem X) = realization (idem X) by
      rw [← map_mul,idem_mul_elem])
  change CornerGroup.action basis parameters (idem X) ((realization (idem X)).hom v).down = _ at e
  exact hv ▸ e

theorem mapDomain_coordinates (X : CountableGraph) (x : groupFunctor.{u}.obj X) :
    (coordinates X x).mapDomain incomingArrow = CornerGroup.coordinates basis parameters x.1.down :=
  (action_coords (𝟙 X) x.1.down).symm.trans (congrArg _ (fixed X x))

theorem coordinates_injective (X : CountableGraph) : Function.Injective (coordinates.{u} X) := by
  intro x y h
  apply Subtype.ext
  apply ULift.ext
  apply Subtype.ext
  have e := (mapDomain_coordinates X x).symm.trans
    ((congrArg (Finsupp.mapDomain incomingArrow) h).trans (mapDomain_coordinates X y))
  exact funext fun i => DFunLike.congr_fun e i

theorem coordinates_map {X Y : CountableGraph} (f : X ⟶ Y) (x : groupFunctor.{u}.obj X) :
    coordinates Y (groupFunctor.map f x) = (coordinates X x).mapDomain (post f) := by
  apply Finsupp.mapDomain_injective (incomingArrow_injective Y)
  rw [mapDomain_coordinates]
  have ec : groupFunctor.{u}.map f ≫ CategoryRing.inclusion realization Y =
      CategoryRing.inclusion realization X ≫ realization (elem f) := by
    change (_ ≫ arrowMap realization f ≫ projection realization Y) ≫ CategoryRing.inclusion realization Y = _
    rw [assoc,assoc,projection_inclusion,arrowMap_comp]
    simp
  have ex : ((groupFunctor.map f x).1).down = CornerGroup.action basis parameters (elem f) x.1.down :=
    congrArg (fun k : groupFunctor.{u}.obj X ⟶ module.{u} => (k.hom x).down) ec
  rw [ex,action_coords,← mapDomain_coordinates,project_post]

/-- Przeździecki, Lemma 3.6, on the category of countable graphs. -/
theorem groupFunctor_map_injective {X Y : CountableGraph} (f : X ⟶ Y) [Mono f] :
    Function.Injective (groupFunctor.{u}.map f) := by
  intro x y h
  apply coordinates_injective X
  apply Finsupp.mapDomain_injective (post_injective f)
  simpa only [coordinates_map] using congrArg (coordinates Y) h

/-- The element idₓ in eₓM. -/
noncomputable def idElement (X : CountableGraph) : groupFunctor.{u}.obj X :=
  (projection realization X).hom (ULift.up (CornerGroup.integer basis parameters 1))

theorem coordinates_idElement (X : CountableGraph) :
    coordinates X (idElement.{u} X) = Finsupp.single ⟨X,𝟙 X⟩ 1 := by
  apply Finsupp.mapDomain_injective (incomingArrow_injective X)
  rw [mapDomain_coordinates,Finsupp.mapDomain_single]
  change CornerGroup.coordinates basis parameters
    (CornerGroup.action basis parameters (idem X) (CornerGroup.integer basis parameters 1)) = _
  rw [CornerGroup.action_integer,mul_one]
  have e := repr_generator (⟨X,X,𝟙 X⟩ : CategoryRing.Arrow CountableGraph)
  let g := (Int.castRingHom ℤ_[2]).toAddMonoidHom
  have eq := congrArg (Finsupp.mapRange.addMonoidHom g) e
  change Finsupp.mapRange g g.map_zero _ = Finsupp.mapRange g g.map_zero _ at eq
  rw [Finsupp.mapRange_single,show g 1 = 1 from Int.cast_one] at eq
  exact Finsupp.ext fun i => DFunLike.congr_fun eq i

end Cotorsion.CountableGraph
