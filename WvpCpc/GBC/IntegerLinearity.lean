import WvpCpc.GBC.IntegerScalars

namespace Cotorsion.GBC.InternalInteger
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

def naturalMap (n : M) := h.relationClass (pairs N) (equivalence N) (h.opair n h.emptySet)
theorem naturalMap_class : h.ClassMap (naturalMap N) :=
  h.classMap_relationClass (h.classMap_const _) (h.classMap_const _) (h.classMap_id.pair h (h.classMap_const _))
theorem naturalMap_val (n : N.Element) : naturalMap N n.1 = ofNat N n := rfl

private def succ (n : N.Element) : N.Element := ⟨_,N.succ n.2⟩
private theorem succ_eq (n : N.Element) : succ N n = 1+n := Subtype.ext (by
  change h.successor n.1 = N.plus (h.successor h.emptySet) n.1; rw [N.succ_plus N.zero n.2,N.zero_plus n.2])

theorem ofNat_add (n m : N.Element) : h.bin (add N) (ofNat N n) (ofNat N m) = ofNat N (n+m) := by
  unfold ofNat
  rw [add_ofPair]; apply (ofPair_eq N).2
  simp [Same,sumRep]

theorem ofNat_mul (n m : N.Element) : h.bin (mul N) (ofNat N n) (ofNat N m) = ofNat N (n*m) := by
  unfold ofNat
  rw [mul_ofPair]; apply (ofPair_eq N).2
  simp [Same,prodRep]

private theorem cast_step (n : N.Element) : ofNat N (succ N n) = h.bin (add N) (one N) (ofNat N n) := by
  rw [succ_eq,← ofNat_add]; rfl

private theorem pair_add_bottom (a : Rep N) : h.bin (add N) (ofPair N a) (ofNat N a.2) = ofNat N a.1 := by
  unfold ofNat
  rw [add_ofPair]; apply (ofPair_eq N).2
  simp [Same,sumRep]

/-- In any internal integer module, the scalar action of each natural number is repeated addition. -/
theorem smul_ofNat {X : Fields M} (A : RightModule h (fields N) X) (n : N.Element) (v : A.toAdditive.Element) :
    h.bin (X 3) (ofNat N n) v.1 = (n • v).1 := by
  let F (k : M) := h.bin (X 3) (naturalMap N k) v.1
  let G (k : M) := h.bin (A.toAdditive.multiples N) k v.1
  have cF : h.ClassMap F := ((h.classMap_const _).apply h (naturalMap_class N)).apply h (h.classMap_const _)
  have cG : h.ClassMap G := ((h.classMap_const _).apply h h.classMap_id).apply h (h.classMap_const _)
  apply N.induction_eq cF cG _ _ n.1 n.2
  · exact (A.zero_smul _ v.2).trans (congrArg Subtype.val (A.toAdditive.scale_zero N v)).symm
  · intro k hk ih
    let l : N.Element := ⟨k,hk⟩
    change h.bin (X 3) (ofNat N (succ N l)) v.1 = ((succ N l) • v).1
    change h.bin (X 3) (ofNat N l) v.1 = (l • v).1 at ih
    rw [cast_step]
    have expand := A.add_smul (one N) (axioms N).one_mem (ofNat N l) (ofPair_mem N (l,0)) v.1 v.2
    change h.bin (X 3) (h.bin (add N) (one N) (ofNat N l)) v.1 = _ at expand
    rw [expand,show h.bin (X 3) (one N) v.1 = v.1 from A.one_smul _ v.2,ih,
      succ_eq,add_smul,one_smul]
    rfl

/-- Scalar multiplication by a formal difference is the difference of the two internal multiples. -/
theorem smul_ofPair {X : Fields M} (A : RightModule h (fields N) X) (a : Rep N) (v : A.toAdditive.Element) :
    h.bin (X 3) (ofPair N a) v.1 = (A.toAdditive.differenceAction N a v).1 := by
  let z : A.toAdditive.Element := ⟨_,h.bin_mem A.smul_func (ofPair_mem N a) v.2⟩
  have e : z + a.2 • v = a.1 • v := by
    apply Subtype.ext
    change h.bin (X 2) (h.bin (X 3) (ofPair N a) v.1) (a.2 • v).1 = (a.1 • v).1
    have expand := A.add_smul (ofPair N a) (ofPair_mem N a) (ofNat N a.2) (ofPair_mem N (a.2,0)) v.1 v.2
    change h.bin (X 3) (h.bin (add N) _ _) v.1 = _ at expand
    rw [← smul_ofNat N A,← smul_ofNat N A,← expand,pair_add_bottom]
  have out : z = a.1 • v - a.2 • v := eq_sub_iff_add_eq.2 e
  exact congrArg Subtype.val out

/-- The internal addition determines the action of the model's integers uniquely. -/
theorem unique_action {X : Fields M} (A : RightModule h (fields N) X) : X 3 = A.toAdditive.integerAction N := by
  apply h.function_ext A.smul_func (A.toAdditive.integerAction_function N)
  intro a ha
  obtain ⟨k,rfl⟩ := represents N ha
  apply h.function_ext (h.mem_functions.1 (h.value_mem A.smul_func (ofPair_mem N k)))
    (h.mem_functions.1 (h.value_mem (A.toAdditive.integerAction_function N) (ofPair_mem N k)))
  intro v hv
  exact (smul_ofPair N A k ⟨v,hv⟩).trans (A.toAdditive.integerAction_pair N k ⟨v,hv⟩).symm

/-- Additive homomorphisms of internal integer modules are linear over the internal integer ring. -/
theorem linear_iff_additive {X Y : Fields M} (A : RightModule h (fields N) X) (B : RightModule h (fields N) Y) {f : M} :
    Linear h (carrier N) X Y f ↔ IsFunction r (X 0) (Y 0) f ∧ ∀ x, r x (X 0) → ∀ y, r y (X 0) →
      h.value f (h.bin (X 2) x y) = h.bin (Y 2) (h.value f x) (h.value f y) := by
  refine ⟨fun L => ⟨L.func,L.map_add⟩,fun ⟨ff,add⟩ => ⟨ff,add,?_⟩⟩
  let L : A.toAdditive.Element →+ B.toAdditive.Element := AddMonoidHom.mk' (fun x => ⟨_,h.value_mem ff x.2⟩)
    (fun x y => Subtype.ext (add _ x.2 _ y.2))
  have nat (n : N.Element) (x : A.toAdditive.Element) : L (n • x) = n • L x := by
    let p (k : M) := h.value f (h.bin (A.toAdditive.multiples N) k x.1)
    let q (k : M) := h.bin (B.toAdditive.multiples N) k (L x).1
    have cp : h.ClassMap p := (h.classMap_const f).apply h (((h.classMap_const _).apply h h.classMap_id).apply h (h.classMap_const _))
    have cq : h.ClassMap q := ((h.classMap_const _).apply h h.classMap_id).apply h (h.classMap_const _)
    refine Subtype.ext (N.induction_eq cp cq ?_ ?_ n.1 n.2)
    · exact congrArg Subtype.val (show L ((0 : N.Element) • x) = (0 : N.Element) • L x by simp)
    · intro k hk ih
      let i : N.Element := ⟨k,hk⟩
      have e : L (i • x) = i • L x := Subtype.ext ih
      exact congrArg Subtype.val (show L ((succ N i) • x) = (succ N i) • L x by simp [succ_eq,add_smul,e])
  intro a ha x hx
  obtain ⟨k,rfl⟩ := represents N ha
  let v : A.toAdditive.Element := ⟨x,hx⟩
  change h.value f (h.bin (X 3) (ofPair N k) v.1) = h.bin (Y 3) (ofPair N k) (L v).1
  rw [smul_ofPair N A k v,smul_ofPair N B k (L v)]
  exact congrArg Subtype.val (show L (A.toAdditive.differenceAction N k v) = B.toAdditive.differenceAction N k (L v) by
    simp only [Additive.differenceAction,map_sub,nat])

end
end Cotorsion.GBC.InternalInteger
