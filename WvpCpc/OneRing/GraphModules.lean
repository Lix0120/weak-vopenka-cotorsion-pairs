import WvpCpc.OneRing.GraphTower
import WvpCpc.OneRing.ModuleMaps

namespace Cotorsion.OneRing
open CategoryTheory Opposite Classical CategoryRing
universe u
variable {κ : Cardinal.{u}}

noncomputable def injComp {X Y Z : DirectedGraph.{u}} (a : Inj X Y) (b : Inj Y Z) : Inj X Z :=
  ⟨a.val ≫ b.val,b.prop.comp a.prop⟩

noncomputable def graphInj {C D : Graphs κ} (a : C ⟶ D) :
    Inj ((graphFunctor κ).obj C) ((graphFunctor κ).obj D) :=
  ⟨(graphFunctor κ).map a,graphFunctor_injective a⟩

noncomputable def injections (κ : Cardinal.{u}) (G : DirectedGraph.{u}) : (Graphs κ)ᵒᵖ ⥤ Type u where
  obj A := Inj ((graphFunctor κ).obj A.unop) G
  map a x := injComp (graphInj a.unop) x
  map_id _ := funext fun x => Subtype.ext (by simp [injComp,graphInj])
  map_comp _ _ := funext fun x => Subtype.ext (by simp [injComp,graphInj])

namespace GraphTower
variable (T : GraphTower κ)

noncomputable def restrictF {X Y : DirectedGraph.{u}} (a : Inj X Y) {i : Ordinal.{u}} :
    T.F i Y → T.F i X
  | .inl f => .inl (a.val ≫ f)
  | .inr (.inl f) => .inr (.inl (injComp a f))
  | .inr (.inr ⟨j,f⟩) => .inr (.inr ⟨j,injComp a f⟩)

noncomputable def family (i : Ordinal.{u}) : (Graphs κ)ᵒᵖ ⥤ Type u where
  obj A := T.F i ((graphFunctor κ).obj A.unop)
  map a := T.restrictF (graphInj a.unop)
  map_id _ := funext fun x => by rcases x with (a|(a|⟨j,a⟩)) <;> simp [restrictF,injComp,graphInj]
  map_comp _ _ := funext fun x => by rcases x with (a|(a|⟨j,a⟩)) <;> simp [restrictF,injComp,graphInj]

end GraphTower

abbrev R (κ : Cardinal.{u}) := ↥(algebra (Graphs κ))
noncomputable abbrev onePoint (κ : Cardinal.{u}) : (Graphs κ)ᵒᵖ ⥤ Type u := (Functor.const _).obj PUnit.{u+1}
noncomputable def kbar (κ : Cardinal.{u}) := ModuleCat.of (R κ)ᵐᵒᵖ (Realization (onePoint κ))
noncomputable def M (κ : Cardinal.{u}) (G : DirectedGraph.{u}) := ModuleCat.of (R κ)ᵐᵒᵖ (Realization (injections κ G))

noncomputable def toPoint {P : (Graphs κ)ᵒᵖ ⥤ Type u} : P ⟶ onePoint κ where
  app _ _ := PUnit.unit

noncomputable def augmentation {P : (Graphs κ)ᵒᵖ ⥤ Type u} :
    Realization P →ₗ[(R κ)ᵐᵒᵖ] Realization (onePoint κ) := realizeMap toPoint

theorem augmentation_surj {P : (Graphs κ)ᵒᵖ ⥤ Type u} (h : ∀ c, Nonempty (P.obj c)) :
    Function.Surjective (augmentation (P := P)) := by
  intro x
  induction x using vector_induction with
  | hz => exact ⟨0,map_zero _⟩
  | ha x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩
  | hs v => exact ⟨delta ⟨v.1,(h _).some⟩,by rcases v with ⟨v,⟨⟩⟩; rw [augmentation,realizeMap_delta]; rfl⟩

theorem kbar_cyclic (κ : Cardinal.{u}) :
    Submodule.span (R κ)ᵐᵒᵖ ({delta ⟨complete κ,PUnit.unit⟩} : Set (Realization (onePoint κ))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  induction v using vector_induction with
  | hz => exact zero_mem _
  | ha x y hx hy => exact add_mem hx hy
  | hs v =>
    obtain ⟨C,⟨⟩⟩ := v
    obtain ⟨f⟩ := hom_complete C
    let a : CategoryRing.Arrow (Graphs κ) := ⟨C,complete κ,f⟩
    have he : MulOpposite.op (element (some a)) • (delta ⟨complete κ,PUnit.unit⟩ : Realization (onePoint κ)) =
        delta ⟨C,PUnit.unit⟩ := by rw [element_smul,pull_delta]; simp [pullBasis,a,onePoint]
    exact he ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

namespace GraphTower
variable (T : GraphTower κ)

noncomputable def E (i : Ordinal.{u}) := ModuleCat.of (R κ)ᵐᵒᵖ (Realization (T.family i))
noncomputable def ε (i : Ordinal.{u}) : T.E i ⟶ kbar κ := ModuleCat.ofHom augmentation
noncomputable def uMap (i : Ordinal.{u}) : M κ (T.obj i) ⟶ kbar κ := ModuleCat.ofHom augmentation
noncomputable def K (i : Ordinal.{u}) := ModuleCat.of (R κ)ᵐᵒᵖ (LinearMap.ker (T.ε i).hom)

noncomputable def inclusion (i : Ordinal.{u}) : injections κ (T.obj i) ⟶ T.family i where
  app _ f := .inl f.val

noncomputable def ι (i : Ordinal.{u}) : M κ (T.obj i) ⟶ T.E i := ModuleCat.ofHom (realizeMap (T.inclusion i))

theorem ι_injective (i : Ordinal.{u}) : Function.Injective (T.ι i) :=
  realizeMap_injective _ (fun _ _ _ h => Subtype.ext (Sum.inl.inj h))

theorem ι_ε (i : Ordinal.{u}) : T.ι i ≫ T.ε i = T.uMap i := by
  apply ModuleCat.hom_ext
  apply realization_ext
  intro a
  change realizeMap toPoint (realizeMap (T.inclusion i) (delta a)) = realizeMap toPoint (delta a)
  rw [realizeMap_delta,realizeMap_delta,realizeMap_delta]
  rfl

theorem ε_surj (i : Ordinal.{u}) : Function.Surjective (T.ε i) := by
  apply augmentation_surj
  intro c
  obtain ⟨f⟩ := hom_complete c.unop
  exact ⟨.inr (.inl (graphInj f))⟩

end GraphTower
end Cotorsion.OneRing
