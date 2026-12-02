import WvpCpc.GBC.PresheafModule

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

variable {O : M → M}

private def fibers (_co : h.ClassMap O) (p : M) := h.imageWith h.classMap_id (h.second p) (O p)
private theorem fibers_class (co : h.ClassMap O) : h.ClassMap (fibers co) :=
  h.classMap_imageWith h.classMap_id h.classMap_second co

def familyBasis (co : h.ClassMap O) (S p : M) := h.unionSet (h.imageWith (fibers_class co) p S)

theorem familyBasis_class (co : h.ClassMap O) (S : M) : h.ClassMap (familyBasis co S) :=
  (h.classMap_imageWith (fibers_class co) h.classMap_id (h.classMap_const S)).comp h h.classMap_unionSet

theorem familyBasis_eq (co : h.ClassMap O) (S p : M) (F : Presheaf h) (o : ∀ C, O (h.opair p C) = F.obj C) :
    F.basis S = familyBasis co S p := by
  apply h.extensional
  intro x
  rw [F.mem_basis,familyBasis,h.mem_unionSet]
  constructor
  · rintro ⟨C,hC,z,hz,rfl⟩
    refine ⟨fibers co (h.opair p C),(h.mem_imageWith _).2 ⟨C,hC,rfl⟩,?_⟩
    have m : r z (O (h.opair p C)) := (o C).symm ▸ hz
    exact (h.mem_imageWith h.classMap_id).2 ⟨z,m,by simp⟩
  · rintro ⟨Y',hY,hx⟩
    obtain ⟨C,hC,rfl⟩ := (h.mem_imageWith _).1 hY
    obtain ⟨z,hz,e⟩ := (h.mem_imageWith h.classMap_id).1 hx
    exact ⟨C,hC,z,o C ▸ hz,by simpa only [id_eq,h.second_pair] using e⟩

/-- Class-uniform linearization for presheaves with a common restriction operation. -/
theorem family (N : NaturalNumbers h) (I S : M) (O : M → M) (co : h.ClassMap O) (ref : Presheaf h) :
    ∃ Y : M → Fields M, (∀ k, h.ClassMap (fun p => Y p k)) ∧
      ∀ p (F : Presheaf h), (∀ C, O (h.opair p C) = F.obj C) → F.pull = ref.pull →
        ∃ E : (F.pointed I S).Extension (TwoElementRing.coefficients N),
          E.fields = Y p ∧ RightModule h (twoElementAlgebra N I S).fields (Y p) := by
  let B := familyBasis co S
  have cb : h.ClassMap B := familyBasis_class co S
  let act (p : M) := ref.act (h.second (h.first p)) (h.second p)
  have ca : h.ClassMap act := by
    have c := (((h.classMap_first.comp h h.classMap_second).pair h h.classMap_second).comp h ref.act_class)
    simpa only [act,Function.comp_def,h.first_pair,h.second_pair] using c
  obtain ⟨Y,cY,E⟩ := PointedRightAction.family (TwoElementRing.coefficients N) (injectiveMonoid h I S)
    cb (h.classMap_const h.emptySet) ca
  refine ⟨Y,cY,?_⟩
  intro p F o same
  have basis := familyBasis_eq co S p F o
  obtain ⟨e,eq⟩ := E p (F.pointed I S) basis rfl (fun a _ x _ => by
    change ref.act (h.second (h.first (h.opair (h.opair p a) x))) (h.second (h.opair (h.opair p a) x)) = F.act a x
    rw [h.first_pair,h.second_pair,h.second_pair]
    simp only [Presheaf.act,same])
  exact ⟨e,eq,eq ▸ e.module (twoElementAlgebra N I S)⟩

/-- The modules Eₐ form a class over the internal ordinals. -/
theorem stage_family (N : NaturalNumbers h) (I S : M) (T : ReverseGraphSystem h) :
    ∃ Y : M → Fields M, (∀ k, h.ClassMap (fun p => Y p k)) ∧
      ∀ i (oi : OrdinalIn r i), ∃ E : ((stage T I oi).pointed I S).Extension (TwoElementRing.coefficients N),
        E.fields = Y i ∧ RightModule h (twoElementAlgebra N I S).fields (Y i) := by
  let O (p : M) := T.presheaf I (h.first p) (h.second p)
  have co := T.presheaf_class I h.classMap_first h.classMap_second
  obtain ⟨Y,cY,ev⟩ := family N I S O co (stage T I h.empty_ordinal)
  exact ⟨Y,cY,fun i oi => ev i (stage T I oi) (fun C => by simp [O,stage]) rfl⟩

/-- The modules Mᵦ form a class over the internal ordinals. -/
theorem injections_family (N : NaturalNumbers h) (I S : M) (T : ReverseGraphSystem h) :
    ∃ Y : M → Fields M, (∀ k, h.ClassMap (fun p => Y p k)) ∧
      ∀ i (oi : OrdinalIn r i), ∃ E : ((injections _ (T.graph i oi)).pointed I S).Extension (TwoElementRing.coefficients N),
        E.fields = Y i ∧ RightModule h (twoElementAlgebra N I S).fields (Y i) := by
  let O (p : M) := graphInjections h (h.second p) (T.obj (h.first p))
  have co := classMap_graphInjections h h.classMap_second (h.classMap_first.comp h T.obj_class)
  obtain ⟨Y,cY,ev⟩ := family N I S O co (injections _ (isGraph_completeGraph h I))
  exact ⟨Y,cY,fun i oi => ev i (injections _ (T.graph i oi)) (fun C => by simp [O,injections]) rfl⟩

end
end Cotorsion.GBC.BoundedGraph.Presheaf
