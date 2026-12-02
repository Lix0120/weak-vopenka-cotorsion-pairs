import WvpCpc.GBC.RelationalExtensions
import WvpCpc.GBC.PresheafKernels

namespace Cotorsion.GBC.RelationalLanguage.Presheaf
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N}
noncomputable section

private theorem familyBasis_eq {O : M → M} (co : h.ClassMap O) (S p : M) (F : L.Presheaf)
    (o : ∀ X, O (h.opair p X)=F.obj X) : F.basis S = BoundedGraph.Presheaf.familyBasis co S p := by
  apply h.extensional
  intro x
  rw [F.mem_basis,BoundedGraph.Presheaf.familyBasis,h.mem_unionSet]
  constructor
  · rintro ⟨X,mX,z,mz,rfl⟩
    refine ⟨_,(h.mem_imageWith _).2 ⟨X,mX,rfl⟩,(h.mem_imageWith h.classMap_id).2 ⟨z,(o X).symm ▸ mz,by simp⟩⟩
  · rintro ⟨t,mt,mx⟩
    obtain ⟨X,mX,rfl⟩ := (h.mem_imageWith _).1 mt
    obtain ⟨z,mz,eq⟩ := (h.mem_imageWith h.classMap_id).1 mx
    exact ⟨X,mX,z,o X ▸ mz,by simpa only [id_eq,h.second_pair] using eq⟩

theorem basis_class (F : M → L.Presheaf) (S : M)
    (co : h.ClassMap (fun p => (F (h.first p)).obj (h.second p))) : h.ClassMap (fun a => (F a).basis S) := by
  have eq : (fun a => (F a).basis S)=BoundedGraph.Presheaf.familyBasis co S := funext (fun a =>
    familyBasis_eq co S a (F a) (fun X => by simp))
  exact eq ▸ BoundedGraph.Presheaf.familyBasis_class co S

theorem linearization_class (F : M → L.Presheaf) (C : L.Category)
    (co : h.ClassMap (fun p => (F (h.first p)).obj (h.second p))) (ref : L.Presheaf)
    (same : ∀ p, (F p).pull=ref.pull) (j : Fin 4) : h.ClassMap (fun p => ((F p).linearization C).fields j) := by
  let act (t : M) := ref.act (h.second (h.first t)) (h.second t)
  have ca : h.ClassMap act := by
    simpa only [act,Function.comp_def,h.first_pair,h.second_pair] using
      (((h.classMap_first.comp h h.classMap_second).pair h h.classMap_second).comp h ref.act_class)
  obtain ⟨Y,cY,ev⟩ := PointedRightAction.family (TwoElementRing.coefficients N) C.monoid
    (basis_class F C.objects co) (h.classMap_const h.emptySet) ca
  have eq (p : M) : ((F p).linearization C).fields=Y p := by
    obtain ⟨E,e⟩ := ev p ((F p).pointed C) rfl rfl (fun a _ x _ => by
      change ref.act (h.second (h.first (h.opair (h.opair p a) x))) (h.second (h.opair (h.opair p a) x))=(F p).act a x
      rw [h.first_pair,h.second_pair,h.second_pair]
      simp only [Presheaf.act,same p])
    exact (((F p).linearization C).fields_unique E).trans e
  exact (show (fun p => Y p j)=(fun p => ((F p).linearization C).fields j) from funext (fun p => congrFun (eq p).symm j)) ▸ cY j

/-- The class of kernel codes used to generate the cotorsion pair of §3. -/
theorem kernel_class (T : L.GenericReverseSystem) (C : L.Category) :
    h.ClassMap (fun a => code h ((stage T a).augmentationKernel C)) := by
  let F := stage T
  let Y := terminal L
  have co : h.ClassMap (fun p => (F (h.first p)).obj (h.second p)) := T.presheaf_class h.classMap_first h.classMap_second
  have b := basis_class F C.objects co
  have ce := linearization_class F C co (F h.emptySet) (fun _ => rfl)
  have ct := Model.ClassMap.table_params h (h.classMap_second.comp h (augmentation Y).generator_class) (h.classMap_const h.emptySet) b
  have cp := FreeModule.map_class (TwoElementRing.coefficients N) b (h.classMap_const (Y.basis C.objects)) ct
  let K (a : M) := (F a).augmentationKernel C
  have cv := classMap_kernelCarrier (ce 0) (h.classMap_const ((Y.linearization C).fields 1)) cp
  have ck (j : Fin 4) : h.ClassMap (fun a => K a j) := by
    fin_cases j
    · exact cv
    · exact ce 1
    · exact h.classMap_restrictBin (ce 2) cv cv
    · exact h.classMap_restrictBin (ce 3) (h.classMap_const (C.algebra.fields 0)) cv
  exact ((ck 0).pair h (ck 1)).pair h ((ck 2).pair h (ck 3))

end
end Cotorsion.GBC.RelationalLanguage.Presheaf
