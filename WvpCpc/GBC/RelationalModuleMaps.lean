import WvpCpc.GBC.RelationalModules
import WvpCpc.GBC.FreeModuleImage

namespace Cotorsion.GBC.RelationalLanguage.Presheaf
open Wilson InternalModule FreeModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {F G : L.Presheaf} (f : Hom F G)
noncomputable section
open scoped Classical

def Hom.onGenerator (x : M) := if x=h.emptySet then h.emptySet else h.opair (h.first x) (f.map (h.first x) (h.second x))

theorem Hom.generator_class : h.ClassMap f.onGenerator :=
  Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const _)) (h.classMap_const _)
    (h.classMap_first.pair h f.internal)

theorem Hom.on_pair (X z : M) : f.onGenerator (h.opair X z)=h.opair X (f.map X z) := by
  have ne : h.opair X z ≠ h.emptySet := fun eq => h.not_mem_empty _ (eq ▸ (show r (h.upair X X) (h.opair X z) from h.mem_upair.2 (Or.inl rfl)))
  simp only [Hom.onGenerator,if_neg ne,h.first_pair,h.second_pair]

theorem Hom.on_zero : f.onGenerator h.emptySet=h.emptySet := if_pos rfl

variable (C : L.Category)

theorem Hom.generator_basis {x : M} (mx : r x (F.basis C.objects)) : r (f.onGenerator x) (G.basis C.objects) := by
  obtain ⟨X,mX,z,mz,rfl⟩ := F.mem_basis.1 mx
  rw [f.on_pair]
  exact G.mem_basis.2 ⟨X,mX,_,f.mem (C.valid X mX) mz,rfl⟩

theorem Hom.generator_mem {x : M} (mx : r x (F.carrier C.objects)) : r (f.onGenerator x) (G.carrier C.objects) := by
  rcases F.mem_carrier.1 mx with rfl | m
  · exact G.mem_carrier.2 (Or.inl f.on_zero)
  · exact G.mem_carrier.2 (Or.inr (f.generator_basis C m))

theorem Hom.equivariant {a x : M} (ma : r a C.carrier) (mx : r x (F.carrier C.objects)) :
    f.onGenerator (F.act a x)=G.act a (f.onGenerator x) := by
  rcases F.mem_carrier.1 mx with rfl | m
  · simp only [act_zero,f.on_zero]
  rcases C.mem_carrier.1 ma with rfl | rfl | ⟨t,mt,rfl⟩
  · simp only [zero_act,f.on_zero]
  · simp only [act_one]
  obtain ⟨Z,_,z,mz,rfl⟩ := F.mem_basis.1 m
  obtain ⟨X,_,Y,_,g,hg,rfl⟩ := C.mem_arrows.1 mt
  by_cases e : Y=Z
  · subst Z
    simp only [f.on_pair,act_arrow,source_tag,target_tag,arrow_tag,ite_true]
    exact congrArg (h.opair X) (f.naturality hg mz)
  · simp only [f.on_pair,act_arrow,target_tag,if_neg e,f.on_zero]

def Hom.basisMap := h.table (f.onGenerator ∘ h.second) (h.classMap_second.comp h f.generator_class) h.emptySet (F.basis C.objects)

theorem Hom.basisMap_value {x : M} (mx : r x (F.basis C.objects)) : h.value (f.basisMap C) x=f.onGenerator x := by
  simp only [Hom.basisMap,h.table_val _ _ _ _ mx,Function.comp_apply,h.second_pair]

theorem Hom.basisMap_function : IsFunction r (F.basis C.objects) (G.basis C.objects) (f.basisMap C) := by
  obtain ⟨_,ff,_⟩ := h.table_function (h.classMap_second.comp h f.generator_class) h.emptySet (F.basis C.objects)
  exact h.IsFunction_of_values ff (fun x mx => (f.basisMap_value C mx).symm ▸ f.generator_basis C mx)

def Hom.moduleMap := FreeModule.map (TwoElementRing.coefficients N) (F.basis C.objects) (G.basis C.objects) (f.basisMap C)

theorem Hom.map_generator {x : M} (mx : r x (F.basis C.objects)) :
    h.value (f.moduleMap C) (FreeModule.basis (TwoElementRing.coefficients N) (F.basis C.objects) x) =
      FreeModule.basis (TwoElementRing.coefficients N) (G.basis C.objects) (f.onGenerator x) :=
  (map_basis _ (f.basisMap_function C) mx).trans (congrArg _ (f.basisMap_value C mx))

theorem Hom.moduleMap_linear : Linear h (C.algebra.fields 0) (F.linearization C).fields (G.linearization C).fields (f.moduleMap C) := by
  let k := TwoElementRing.coefficients N
  let P := F.pointed C
  let Q := G.pointed C
  let E := F.linearization C
  let D := G.linearization C
  have lin := map_linear k (f.basisMap_function C)
  let u := mapOfCode k lin
  have value (x : M) (mx : r x P.carrier) : u (P.vector k x mx)=Q.vector k (f.onGenerator x) (f.generator_mem C mx) := by
    rcases F.mem_carrier.1 mx with rfl | m
    · rw [show P.vector k h.emptySet mx=0 from P.vector_zero k mx,map_zero]
      apply Subtype.ext
      exact ((congrArg (Q.elem k) f.on_zero).trans (show Q.elem k h.emptySet=(0 : Vector k Q.basis).1 from if_pos rfl)).symm
    · let i : Point (r:=r) P.basis := ⟨x,m⟩
      let j : Point (r:=r) Q.basis := ⟨f.onGenerator x,f.generator_basis C m⟩
      rw [P.vector_basis k i mx,Q.vector_basis k j (f.generator_mem C mx)]
      exact Subtype.ext (f.map_generator C m)
  apply E.linear_of_basis k D C.algebra lin
  intro i x
  have mi := ((C.monoid.nonzero _).1 i.2).1
  have mx := ((P.nonzero _).1 x.2).1
  change u (E.B.op (basisVector k i) (basisVector k x))=D.B.op (basisVector k i) (u (basisVector k x))
  rw [← ContractedMonoidRing.vector_basis k C.monoid i mi,← P.vector_basis k x mx,E.on_action,value,value,D.on_action]
  exact Subtype.ext (congrArg (Q.elem k) (f.equivariant C mi mx))

theorem Hom.moduleMap_onto (surj : ∀ X, r X C.objects → ∀ y, r y (G.obj X) → ∃ z, r z (F.obj X) ∧ f.map X z=y)
    {y : M} (my : r y ((G.linearization C).fields 0)) :
    ∃ x, r x ((F.linearization C).fields 0) ∧ h.value (f.moduleMap C) x=y := by
  apply lift_of_support_in_range _ (f.basisMap_function C) ⟨y,my⟩
  intro j _
  obtain ⟨X,mX,v,mv,eq⟩ := G.mem_basis.1 j.2
  obtain ⟨z,mz,e⟩ := surj X mX v mv
  have m := F.mem_basis.2 ⟨X,mX,z,mz,rfl⟩
  exact ⟨_,m,(f.basisMap_value C m).trans ((f.on_pair X z).trans ((congrArg (h.opair X) e).trans eq))⟩

end
end Cotorsion.GBC.RelationalLanguage.Presheaf
