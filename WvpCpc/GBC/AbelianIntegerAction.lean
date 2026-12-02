import WvpCpc.GBC.AbelianNaturalAction

namespace Cotorsion.GBC.InternalModule.Additive
open Wilson InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {U z o : M} (A : Additive h U z o) (N : NaturalNumbers h)
noncomputable section

def differenceAction (a : Rep N) (x : A.Element) := a.1 • x - a.2 • x

private theorem difference_eq {a b : Rep N} (e : Same N a b) (x : A.Element) : A.differenceAction N a x = A.differenceAction N b x := by
  have v := congrArg (fun k : N.Element => k • x) e
  change (a.1 + b.2) • x = (b.1 + a.2) • x at v
  simp only [add_smul] at v
  exact sub_eq_sub_iff_add_eq_add.mpr v

private theorem action_exists : ∃ S, IsFunction r (carrier N) (h.functions U U) S ∧
    ∀ a : Rep N, ∀ x : A.Element, h.bin S (ofPair N a) x.1 = (A.differenceAction N a x).1 := by
  let nat (f g : M → M) (cf : h.ClassMap f) (cg : h.ClassMap g) := ((h.classMap_const (A.multiples N)).apply h cf).apply h cg
  let l := nat _ _ (h.classMap_first.comp h h.classMap_first) h.classMap_second
  let k := nat _ _ (h.classMap_first.comp h h.classMap_second) h.classMap_second
  let both := ((h.classMap_const o).apply h l).apply h ((h.classMap_const A.negMap).apply h k)
  obtain ⟨g,fg,eg⟩ := both.curry (X:=pairs N) (Y:=U) (Z:=U) (fun p hp t ht => by
    obtain ⟨a,rfl⟩ := represents_pair N hp
    simpa [encode,Model.bin,Function.comp] using (A.differenceAction N a ⟨t,ht⟩).2)
  have val (a : Rep N) (x : A.Element) : h.bin g (encode N a) x.1 = (A.differenceAction N a x).1 := by
    simpa [encode,Function.comp] using eg _ (encode_mem N a) _ x.2
  let q := h.quotientMap (pairs N) (equivalence N)
  have fq := h.quotientMap_function (pairs N) (equivalence N)
  have eqv (a : Rep N) : h.value q (encode N a) = ofPair N a := h.quotientMap_value (encode_mem N a)
  have sur (x : M) (hx : r x (carrier N)) : ∃ a, r a (pairs N) ∧ h.value q a = x := by
    obtain ⟨a,rfl⟩ := represents N hx
    exact ⟨_,encode_mem N a,eqv a⟩
  have idsur (x : M) (hx : r x U) : ∃ t, r t U ∧ h.value (h.identity U) t = x := ⟨x,hx,h.identity_value hx⟩
  obtain ⟨S,fs,ev⟩ := h.binary_desc fq sur (h.identity_function U) idsur (h.identity_function U) fg (fun a ha x hx b hb y hy ab xy => by
    obtain ⟨a,rfl⟩ := represents_pair N ha
    obtain ⟨b,rfl⟩ := represents_pair N hb
    rw [h.identity_value hx,h.identity_value hy] at xy
    subst y
    rw [h.identity_value (h.bin_mem fg (encode_mem N a) hx),h.identity_value (h.bin_mem fg (encode_mem N b) hx),val a ⟨x,hx⟩,val b ⟨x,hx⟩]
    exact congrArg Subtype.val (A.difference_eq N ((ofPair_eq N).1 ((eqv a).symm.trans (ab.trans (eqv b)))) _))
  refine ⟨S,fs,fun a x => ?_⟩
  have e := ev _ (encode_mem N a) _ x.2
  change h.bin S (h.value q _) _ = _ at e
  rw [eqv,h.identity_value x.2,h.identity_value (h.bin_mem fg (encode_mem N a) x.2)] at e
  exact e.trans (val a x)

def integerAction := (A.action_exists N).choose
theorem integerAction_function : IsFunction r (carrier N) (h.functions U U) (A.integerAction N) := (A.action_exists N).choose_spec.1
theorem integerAction_pair (a : Rep N) (x : A.Element) : h.bin (A.integerAction N) (ofPair N a) x.1 = (A.differenceAction N a x).1 :=
  (A.action_exists N).choose_spec.2 a x

def integerModule : Fields M := ![U,z,o,A.integerAction N]

/-- The integer module associated to an internal abelian group. -/
theorem integerModule_axioms : RightModule h (fields N) (A.integerModule N) := by
  refine ⟨A,A.integerAction_function N,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    change h.bin (A.integerAction N) (ofPair N (1,0)) x = x
    rw [A.integerAction_pair N _ ⟨x,hx⟩]
    apply congrArg Subtype.val (show A.differenceAction N (1,0) ⟨x,hx⟩ = ⟨x,hx⟩ by simp [differenceAction])
  · intro a ha b hb x hx
    obtain ⟨a,rfl⟩ := represents N ha
    obtain ⟨b,rfl⟩ := represents N hb
    change h.bin (A.integerAction N) (h.bin (mul N) _ _) _ = h.bin (A.integerAction N) _ (h.bin (A.integerAction N) _ _)
    let t : A.Element := ⟨x,hx⟩
    rw [mul_ofPair,A.integerAction_pair N _ t,A.integerAction_pair N b t,A.integerAction_pair N a (A.differenceAction N b t)]
    apply congrArg Subtype.val
    dsimp [differenceAction,prodRep]
    simp only [add_smul,mul_smul,smul_sub]
    simp only [smul_comm b.1 a.1 t,smul_comm b.2 a.2 t,smul_comm b.1 a.2 t,smul_comm b.2 a.1 t]
    abel
  · intro a ha x hx y hy
    obtain ⟨a,rfl⟩ := represents N ha
    let t : A.Element := ⟨x,hx⟩
    let u : A.Element := ⟨y,hy⟩
    change h.bin (A.integerAction N) _ (t+u).1 = h.bin o (h.bin (A.integerAction N) _ t.1) (h.bin (A.integerAction N) _ u.1)
    rw [A.integerAction_pair,A.integerAction_pair,A.integerAction_pair]
    exact congrArg Subtype.val (show A.differenceAction N a (t+u) = A.differenceAction N a t + A.differenceAction N a u by simp only [differenceAction,smul_add]; abel)
  · intro a ha
    obtain ⟨a,rfl⟩ := represents N ha
    change h.bin (A.integerAction N) _ (0 : A.Element).1 = (0 : A.Element).1
    rw [A.integerAction_pair]
    exact congrArg Subtype.val (show A.differenceAction N a 0 = 0 by simp [differenceAction])
  · intro a ha b hb x hx
    obtain ⟨a,rfl⟩ := represents N ha
    obtain ⟨b,rfl⟩ := represents N hb
    let t : A.Element := ⟨x,hx⟩
    change h.bin (A.integerAction N) (h.bin (add N) _ _) t.1 = h.bin o (h.bin (A.integerAction N) _ t.1) (h.bin (A.integerAction N) _ t.1)
    rw [add_ofPair,A.integerAction_pair,A.integerAction_pair,A.integerAction_pair]
    exact congrArg Subtype.val (show A.differenceAction N (sumRep N a b) t = A.differenceAction N a t + A.differenceAction N b t by
      simp only [differenceAction,sumRep,add_smul]; abel)
  · intro x hx
    change h.bin (A.integerAction N) (ofPair N (0,0)) x = z
    rw [A.integerAction_pair N _ ⟨x,hx⟩]
    exact congrArg Subtype.val (show A.differenceAction N (0,0) ⟨x,hx⟩ = 0 by simp [differenceAction])

end
end Cotorsion.GBC.InternalModule.Additive
