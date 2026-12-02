import WvpCpc.GBC.CodedLinearMaps
import WvpCpc.GBC.FreeModuleInjections

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (k : Coefficients h)
noncomputable section

private theorem nonzero_class : {p | h.value (h.first p) (h.second p) ≠ k.zero} ∈ classes :=
  h.class_neg ((h.classMap_first.apply h h.classMap_second).equalizer h (h.classMap_const k.zero))

/-- The support of a coefficient vector as a set in the model. -/
def support (I v : M) := h.classSection (nonzero_class k) v I

theorem support_class {I v : M → M} (cI : h.ClassMap I) (cv : h.ClassMap v) :
    h.ClassMap (fun p => support k (I p) (v p)) := h.classMap_classSection _ cv cI

theorem mem_support {I v i : M} : r i (support k I v) ↔ r i I ∧ h.value v i ≠ k.zero := by
  simp only [support,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

/-- The support is finite in the model. -/
theorem support_finite {I v : M} (hv : r v (coefficients k I)) :
    ∃ n, r n k.naturals.set ∧ ∃ f, Injection h (support k I v) n f := by
  obtain ⟨_,w,hw,cover⟩ := (mem_carrier k.naturals _).1 hv
  obtain ⟨n,hn,fw⟩ := k.naturals.mem_words.1 hw
  obtain ⟨g,cg,inv⟩ := ModelOps.partial_inverse h ((h.classMap_const w).apply h h.classMap_id) n
  have pre (i : M) (hi : r i (support k I v)) : r (g i) n ∧ h.value w (g i) = i := by
    obtain ⟨m,nz⟩ := (mem_support k).1 hi
    exact inv i ((word_range fw).1 (cover i m nz))
  obtain ⟨_,f,ff,ev,_⟩ := cg.onSet h (support k I v)
  refine ⟨n,hn,f,h.IsFunction_of_values ff (fun i hi => (ev i hi).symm ▸ (pre i hi).1),?_⟩
  intro i hi j hj eq
  rw [ev i hi,ev j hj] at eq
  exact (pre i hi).2.symm.trans ((congrArg (h.value w) eq).trans (pre j hj).2)

/-- Each nonzero coordinate of the image is in the support of the image of a basis vector in the original support. -/
theorem mem_support_linear {I J f : M} (hf : Linear h k.carrier (fields k I) (fields k J) f)
    (v : Vector k I) {j : M} (hj : r j (support k J (h.value f v.1))) :
    ∃ i, r i (support k I v.1) ∧ r j (support k J (h.value f (basis k I i))) := by
  classical
  obtain ⟨mj,nz⟩ := (mem_support k).1 hj
  let q : Point (r := r) J := ⟨j,mj⟩
  let L := mapOfCode k hf
  have c := (((h.classMap_const f).apply h h.classMap_id).apply h (h.classMap_const j)).equalizer h (h.classMap_const k.zero)
  obtain ⟨S,mem⟩ := h.separation _ c (coefficients k I)
  have eq (x : Vector k I) : r x.1 S ↔ coeff k (L x) q = 0 := by
    change r x.1 S ↔ _
    rw [mem,and_iff_right x.2]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have sub : Closed (h := h) S k.fields (fields k I) := by
    refine ⟨fun x hx => ((mem x).1 hx).1,(eq 0).2 (by simp),?_,?_⟩
    · intro x hx y hy
      let a : Vector k I := ⟨x,((mem x).1 hx).1⟩
      let b : Vector k I := ⟨y,((mem y).1 hy).1⟩
      exact (eq (a+b)).2 (by rw [map_add,coeff_add,(eq a).1 hx,(eq b).1 hy,zero_add])
    · intro a ha x hx
      let s : k.Element := ⟨a,ha⟩
      let b : Vector k I := ⟨x,((mem x).1 hx).1⟩
      exact (eq (s • b)).2 (by rw [map_smul,coeff_smul,(eq b).1 hx,mul_zero])
  by_contra none
  have m := mem_of_basis k sub v (fun i hi => (eq (basisVector k i)).2 (by
    by_contra ne
    exact none ⟨i.1,(mem_support k).2 ⟨i.2,fun e => hi (Subtype.ext e)⟩,
      (mem_support k).2 ⟨mj,fun e => ne (Subtype.ext e)⟩⟩))
  exact nz (congrArg Subtype.val ((eq v).1 m))

theorem mem_support_map {I J f : M} (hf : IsFunction r I J f) (v : Vector k I)
    {j : M} (hj : r j (support k J (h.value (map k I J f) v.1))) :
    ∃ i, r i (support k I v.1) ∧ h.value f i = j := by
  classical
  obtain ⟨i,hi,m⟩ := mem_support_linear k (map_linear k hf) v hj
  obtain ⟨mj,nz⟩ := (mem_support k).1 m
  refine ⟨i,hi,?_⟩
  by_contra ne
  exact nz (by rw [map_basis k hf ((mem_support k).1 hi).1,basis_val k mj,if_neg ne])

/-- A section of the restriction to the support gives the cardinal inequality for supports. -/
theorem support_injection {A B : M} {F : M → M} (cF : h.ClassMap F)
    (cover : ∀ y, r y B → ∃ x, r x A ∧ F x = y) :
    ∃ g, Injection h B A g ∧ ∀ y, r y B → F (h.value g y) = y := by
  obtain ⟨G,cG,inv⟩ := ModelOps.partial_inverse h cF A
  obtain ⟨_,g,fg,ev,_⟩ := cG.onSet h B
  have pre (y : M) (hy : r y B) : r (h.value g y) A ∧ F (h.value g y) = y := by
    rw [ev y hy]
    exact inv _ (cover y hy)
  refine ⟨g,⟨h.IsFunction_of_values fg (fun y hy => (pre y hy).1),?_⟩,fun y hy => (pre y hy).2⟩
  intro x hx y hy e
  exact (pre x hx).2.symm.trans ((congrArg F e).trans (pre y hy).2)

theorem support_map_injection {I J f : M} (hf : IsFunction r I J f) (v : Vector k I) :
    ∃ g, Injection h (support k J (h.value (map k I J f) v.1)) (support k I v.1) g ∧
      ∀ j, r j (support k J (h.value (map k I J f) v.1)) → h.value f (h.value g j) = j :=
  support_injection ((h.classMap_const f).apply h h.classMap_id) (fun _ hj => mem_support_map k hf v hj)

/-- A nonzero multiple of a single basis vector has nonzero image under the induced map of free modules. -/
theorem eq_zero_of_subsingleton_support {I J f : M} (hf : IsFunction r I J f) (v : Vector k I)
    (one : ∀ i, r i (support k I v.1) → ∀ j, r j (support k I v.1) → i = j)
    (image : h.value (map k I J f) v.1 = zero k J) : v = 0 := by
  classical
  let L := mapOfCode k (map_linear k hf)
  have z : L v = 0 := Subtype.ext image
  apply ext k
  intro i
  rw [coeff_zero]
  by_contra nz
  have mi := (mem_support k).2 ⟨i.2,fun e => nz (Subtype.ext e)⟩
  have e : v = coeff k v i • basisVector k i := by
    apply ext k
    intro j
    rw [coeff_smul,coeff_basis]
    by_cases ij : i = j
    · simp [← ij]
    · rw [if_neg ij,mul_zero]
      by_contra ne
      exact ij (Subtype.ext (one i.1 mi j.1 ((mem_support k).2 ⟨j.2,fun t => ne (Subtype.ext t)⟩)))
  let j : Point (r := r) J := ⟨_,h.value_mem hf i.2⟩
  have basis_image : L (basisVector k i) = basisVector k j := Subtype.ext (map_basis k hf i.2)
  have zz : coeff k (L v) j = coeff k 0 j := congrArg (fun w => coeff k w j) z
  rw [e,map_smul,basis_image,coeff_smul,coeff_basis,if_pos rfl,mul_one,coeff_zero] at zz
  exact nz zz

end
end Cotorsion.GBC.InternalModule.FreeModule
