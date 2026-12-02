import WvpCpc.GBC.AllowedCoordinates
import WvpCpc.GBC.TwoElementCoefficients

namespace Cotorsion.GBC.BoundedGraph.Charts.Translations
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} {D : Charts (h := h) H I S} {F : Presheaf h} {k : Coefficients h} {z : M}
variable (T : D.Translations F k z) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
local notation "J" => smallSubsets h H I
local notation "B" => D.reducedBasis F z
noncomputable section

include sub gH in
theorem allowed_finite (mz : r z (F.obj H)) {a : M} (ha : r a J) (dir : Directed (r := r) J)
    (bounded : BoundedSubadditive k.naturals J) (binary : ∀ u, r u k.carrier → u=k.zero ∨ u=k.one) :
    ∃ n, k.naturals.HasSize (T.allowed a) n := by
  let Q := T.systems sub gH mz ha
  let origin' := origin (D := D) (F := F) (k := k) (z := z)
  let E := Q.exceptions origin' (fun cb ci => origin_class cb ci) a
  obtain ⟨n,hn⟩ := T.finite_bad sub gH mz ha dir bounded
  suffices maps : ∀ v, r v (T.allowed a) → r (support k (B a) v) (h.powerSet E) by
    apply k.naturals.finite_of_class_injection (k.naturals.finite_powerSet hn) (support_class k (h.classMap_const (B a)) h.classMap_id) maps
    intro v mv w mw e
    change support k (B a) v = support k (B a) w at e
    have fv := isFunction k.naturals _ (T.mem_allowed.1 mv).1
    have fw := isFunction k.naturals _ (T.mem_allowed.1 mw).1
    apply h.function_ext fv fw
    intro b mb
    have iff : h.value v b ≠ k.zero ↔ h.value w b ≠ k.zero := by
      have q : r b (support k (B a) v) ↔ r b (support k (B a) w) := by rw [e]
      simpa only [mem_support,mb,true_and] using q
    by_cases nonzero : h.value v b ≠ k.zero
    · exact ((binary _ (h.value_mem fv mb)).resolve_left nonzero).trans
        ((binary _ (h.value_mem fw mb)).resolve_left (iff.1 nonzero)).symm
    · exact (not_not.mp nonzero).trans (not_not.mp (fun m => nonzero (iff.2 m))).symm
  intro v mv
  apply (h.mem_powerSet _ _).2
  intro b mb
  obtain ⟨mem,nz⟩ := (mem_support k).1 mb
  apply (Q.mem_exceptions _ _).2
  refine ⟨mem,?_⟩
  rintro ⟨s,hs,at0⟩
  apply nz
  have eq := (T.mem_allowed.1 mv).2 b mem s ((T.sectionAt_iff sub gH mz ha).2 hs)
  rw [eq,at0]
  exact congrArg Subtype.val (coeff_zero k ⟨b,mem⟩)

theorem two_coefficients (N : NaturalNumbers h) (x : M) (mx : r x (TwoElementRing.coefficients N).carrier) :
    x = (TwoElementRing.coefficients N).zero ∨ x = (TwoElementRing.coefficients N).one := by
  obtain ⟨b,rfl⟩ := (TwoElementRing.mem_carrier h).1 mx
  cases b <;> simp [TwoElementRing.coefficients,TwoElementRing.fields,InternalModule.Coefficients.zero,InternalModule.Coefficients.one]

include sub gH in
theorem refine_section {a i b c s : M} (ha : r a J) (hi : r i J) (ai : SubsetOf r a i) (pc : D.point F a i c = b)
    (hs : T.SectionAt a b s) : ∃ t, T.SectionAt i c t ∧ ∀ j, r j (cone (h := h) J i) →
      h.value t j = project k (B j) (D.pointFiber F z i j c) (h.value s j) := by
  let V := cone (h := h) J i
  let ab (j : M) (hj : r j V) : r j (cone (h := h) J a) :=
    mem_cone.2 ⟨(mem_cone.1 hj).1,fun x mx => (mem_cone.1 hj).2 x (ai x mx)⟩
  let x (j : M) (hj : r j V) : Vector k (B j) := ⟨_,(mem_fixed.1 (hs.mem j (ab j hj))).1⟩
  obtain ⟨_,t,ft,ev,_⟩ := (D.mask_class F k z (h.classMap_const i) h.classMap_id (h.classMap_const c)
    ((h.classMap_const s).apply h h.classMap_id)).onSet h V
  have value (j : M) (hj : r j V) : h.value t j = (D.mask F k z i j c (x j hj)).1 := ev j hj
  refine ⟨t,⟨h.IsFunction_of_values ft (fun j hj => h.mem_range.2 ⟨j,h.entry_value ft hj⟩),?_,?_⟩,ev⟩
  · intro j hj
    rw [value j hj]
    exact mem_fixed.2 ⟨(D.mask F k z i j c (x j hj)).2,project_idem k _⟩
  · intro j hj l hl jl
    obtain ⟨mj,ij⟩ := mem_cone.1 hj
    obtain ⟨ml,_⟩ := mem_cone.1 hl
    have eq : T.restriction sub gH a b mj ml jl (x l hl) = x j hj := Subtype.ext (hs.restrict j (ab j hj) l (ab l hl) jl)
    rw [value j hj,value l hl]
    apply congrArg Subtype.val (show T.restriction sub gH i c mj ml jl (D.mask F k z i l c (x l hl)) =
      D.mask F k z i j c (x j hj) from ?_)
    rw [← eq,restriction,restriction,map_add,D.mask_push F k z sub gH hi mj ml ij jl,D.mask_nested F k z sub gH ha hi mj ai ij pc]

def affineMap {a i : M} (ha : r a J) (hi : r i J) (ai : SubsetOf r a i) (x : Vector k (B i)) :=
  D.pushMap F k z sub gH ha hi ai x + T.vector ha hi ai

theorem res_allowed {a i : M} (ha : r a J) (hi : r i J) (ai : SubsetOf r a i) (x : Vector k (B i)) (mx : r x.1 (T.allowed i)) :
    r (T.affineMap sub gH ha hi ai x).1 (T.allowed a) := by
  have same := (T.mem_allowed.1 mx).2
  apply T.mem_allowed.2
  refine ⟨(T.affineMap sub gH ha hi ai x).2,?_⟩
  intro b mb s hs
  have mi : r i (cone (h := h) J a) := mem_cone.2 ⟨hi,ai⟩
  have ma : r a (cone (h := h) J a) := mem_cone.2 ⟨ha,fun _ m => m⟩
  let y : Vector k (B i) := ⟨_,(mem_fixed.1 (hs.mem i mi)).1⟩
  let w : Vector k (B a) := ⟨_,(mem_fixed.1 (hs.mem a ma)).1⟩
  have fixedY : D.mask F k z a i b y = y := (mem_fixed.1 (hs.mem i mi)).2
  have eq : D.mask F k z a i b x = y := by
    apply FreeModule.ext k
    intro c
    rw [mask,coeff_project]
    by_cases m : r c.1 (D.pointFiber F z a i b)
    · rw [if_pos m]
      obtain ⟨t,ht,et⟩ := T.refine_section sub gH ha hi ai ((D.mem_pointFiber F z).1 m).2 hs
      have E := same c.1 c.2 t ht
      rw [et _ (mem_cone.2 ⟨hi,fun _ m => m⟩)] at E
      exact Subtype.ext (E.trans (congrArg Subtype.val (D.mask_self_coeff F k z sub hi c y)))
    · rw [if_neg m,← fixedY,mask,coeff_project,if_neg m]
  have sectionEq : T.restriction sub gH a b ha hi ai y = w := Subtype.ext (hs.restrict a ma i mi ai)
  have valEq : D.mask F k z a a b (T.affineMap sub gH ha hi ai x) = w := by
    rw [affineMap,map_add,D.mask_push F k z sub gH ha ha hi (fun _ m => m) ai,eq]
    exact sectionEq
  let cb : Point (r := r) (B a) := ⟨b,mb⟩
  exact congrArg Subtype.val ((D.mask_self_coeff F k z sub ha cb _).symm.trans (congrArg (fun v => coeff k v cb) valEq))

end
end Cotorsion.GBC.BoundedGraph.Charts.Translations
