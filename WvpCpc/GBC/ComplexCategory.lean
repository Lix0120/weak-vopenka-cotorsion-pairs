import WvpCpc.GBC.ComplexFull
import WvpCpc.GBC.MaterialModuleCat

namespace Cotorsion.GBC.InternalModule.Complex
open CategoryTheory
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section

instance : Category (Complex h R) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.comp
  id_comp F := Hom.ext (fun i => Model.identity_compose_values (F.linear i).func)
  comp_id F := Hom.ext (fun i => Model.compose_identity_values (F.linear i).func)
  assoc F G K := Hom.ext (fun i => Model.compose_assoc_values (F.linear i).func (G.linear i).func (K.linear i).func)

def totalFunctor (A : RingAxioms h R) : Complex h R ⥤ MaterialModuleCat h (TriangularRing.fields (h:=h) R) where
  obj K := ⟨K.total,K.total_module A⟩
  map F := ⟨F.totalMap,mem_homs.2 (F.totalMap_linear A)⟩
  map_id K := Subtype.ext (Hom.totalMap_id (K:=K) A)
  map_comp F G := Subtype.ext (F.totalMap_comp A G)

instance (A : RingAxioms h R) : (totalFunctor A).Full where
  map_surjective {K L} f := by
    obtain ⟨F,eq,_⟩ := existsUnique_map A (K:=K) (L:=L) (MaterialModuleCat.linear f)
    exact ⟨F,Subtype.ext eq⟩

instance (A : RingAxioms h R) : (totalFunctor A).Faithful where
  map_injective {K L} {F G} e := by
    let U := existsUnique_map A (K:=K) (L:=L) (G.totalMap_linear A)
    exact U.unique (show F.totalMap=G.totalMap from congrArg Subtype.val e) rfl

def material (K : Complex h R) : ShortComplex (MaterialModuleCat h R) :=
  ShortComplex.mk (X₁:=(⟨K.X₁,K.m₁⟩ : MaterialModuleCat h R)) (X₂:=⟨K.X₂,K.m₂⟩) (X₃:=⟨K.X₃,K.m₃⟩)
    ⟨K.f,mem_homs.2 K.lf⟩ ⟨K.g,mem_homs.2 K.lg⟩ (by
      apply MaterialModuleCat.hom_ext
      intro x mx
      exact (h.compose_value K.lf.func mx).trans ((K.zero x mx).trans (MaterialModuleCat.zero_val (X:=(⟨K.X₁,K.m₁⟩ : MaterialModuleCat h R)) (Y:=(⟨K.X₃,K.m₃⟩ : MaterialModuleCat h R)) mx).symm))

def ofMaterial (Q : ShortComplex (MaterialModuleCat h R)) : Complex h R where
  X₁ := Q.X₁.fields
  X₂ := Q.X₂.fields
  X₃ := Q.X₃.fields
  m₁ := Q.X₁.module
  m₂ := Q.X₂.module
  m₃ := Q.X₃.module
  f := Q.f.1
  g := Q.g.1
  lf := MaterialModuleCat.linear _
  lg := MaterialModuleCat.linear _
  zero x mx := (h.compose_value (MaterialModuleCat.linear Q.f).func mx).symm.trans
    ((congrArg (fun u : Q.X₁ ⟶ Q.X₃ => h.value u.1 x) Q.zero).trans (MaterialModuleCat.zero_val mx))

def materialMap {K L : Complex h R} (F : Hom K L) : K.material ⟶ L.material :=
  ShortComplex.homMk ⟨F.map 0,mem_homs.2 (F.linear 0)⟩ ⟨F.map 1,mem_homs.2 (F.linear 1)⟩ ⟨F.map 2,mem_homs.2 (F.linear 2)⟩
    (MaterialModuleCat.hom_ext (fun x mx=> (h.compose_value (F.linear 0).func mx).trans ((F.comm₁₂ x mx).trans (h.compose_value K.lf.func mx).symm)))
    (MaterialModuleCat.hom_ext (fun x mx=> (h.compose_value (F.linear 1).func mx).trans ((F.comm₂₃ x mx).trans (h.compose_value K.lg.func mx).symm)))

def ofMaterialMap {K L : Complex h R} (F : K.material ⟶ L.material) : Hom K L where
  map := ![F.τ₁.1,F.τ₂.1,F.τ₃.1]
  linear i := by
    fin_cases i
    · exact MaterialModuleCat.linear F.τ₁
    · exact MaterialModuleCat.linear F.τ₂
    · exact MaterialModuleCat.linear F.τ₃
  comm₁₂ x mx := (h.compose_value (MaterialModuleCat.linear F.τ₁).func mx).symm.trans ((congrArg (fun u : K.material.X₁ ⟶ L.material.X₂ => h.value u.1 x) F.comm₁₂).trans (h.compose_value K.lf.func mx))
  comm₂₃ x mx := (h.compose_value (MaterialModuleCat.linear F.τ₂).func mx).symm.trans ((congrArg (fun u : K.material.X₂ ⟶ L.material.X₃ => h.value u.1 x) F.comm₂₃).trans (h.compose_value K.lg.func mx))

def materialFunctor (h : Model r classes) (R : RingFields M) : Complex h R ⥤ ShortComplex (MaterialModuleCat h R) where
  obj := material
  map := materialMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (materialFunctor h R).Full where
  map_surjective f := ⟨ofMaterialMap f,rfl⟩
instance : (materialFunctor h R).Faithful where
  map_injective {K L} {F G} e := by
    apply Hom.ext
    intro i
    fin_cases i
    · exact congrArg (fun t : K.material ⟶ L.material=>t.τ₁.1) e
    · exact congrArg (fun t : K.material ⟶ L.material=>t.τ₂.1) e
    · exact congrArg (fun t : K.material ⟶ L.material=>t.τ₃.1) e
instance : (materialFunctor h R).EssSurj where
  mem_essImage Q := ⟨ofMaterial Q,⟨Iso.refl Q⟩⟩
instance : (materialFunctor h R).IsEquivalence where

end
end Cotorsion.GBC.InternalModule.Complex
