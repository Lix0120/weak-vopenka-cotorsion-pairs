import WvpCpc.GBC.SalceOperations
import WvpCpc.GBC.ExtensionPoints

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Model
theorem ClassMap.curry {f : M → M} (hf : h.ClassMap f) {X Y Z : M}
    (mem : ∀ x, r x X → ∀ y, r y Y → r (f (h.opair x y)) Z) :
    ∃ t, IsFunction r X (h.functions Y Z) t ∧
      ∀ x, r x X → ∀ y, r y Y → h.bin t x y = f (h.opair x y) := by
  obtain ⟨_,t,ht,ev,_⟩ := (hf.table h (h.classMap_const Y)).onSet h X
  have e (x : M) (hx : r x X) : h.value t x = h.table f hf x Y := ev _ hx
  refine ⟨t,h.IsFunction_of_values ht (fun x hx => ?_),fun x hx y hy => ?_⟩
  · rw [e _ hx]
    obtain ⟨_,ff,eqn⟩ := h.table_function hf x Y
    exact h.mem_functions.2 (h.IsFunction_of_values ff (fun y hy => eqn _ hy ▸ mem x hx y hy))
  · rw [Model.bin,e _ hx,h.table_val _ _ _ _ hy]
end Model

namespace InternalModule
variable {R : RingFields M} {X E V : Fields M} {j k : M}

/-- Every nonzero cyclic submodule meets the image of j in a nonzero element. -/
def Essential (h : Model r classes) (R : RingFields M) (X E : Fields M) (j : M) : Prop :=
  ∀ e, r e (E 0) → e ≠ E 1 → ∃ a, r a (R 0) ∧ ∃ x, r x (X 0) ∧
    h.bin (E 3) a e = h.value j x ∧ h.value j x ≠ E 1

theorem Essential.identity (ring : RingAxioms h R) (hX : RightModule h R X) :
    Essential h R X X (h.identity (X 0)) := by
  intro e he ne
  exact ⟨_,ring.one_mem,e,he,(hX.one_smul _ he).trans (h.identity_value he).symm,by rwa [h.identity_value he]⟩

theorem Essential.comp (ring : RingAxioms h R) (hE : RightModule h R E)
    (hV : RightModule h R V) (J : Linear h (R 0) X E j) (K : Linear h (R 0) E V k)
    (inj : ∀ x, r x (E 0) → ∀ y, r y (E 0) → h.value k x = h.value k y → x = y)
    (essJ : Essential h R X E j) (essK : Essential h R E V k) : Essential h R X V (h.compose j k) := by
  intro v hv nv
  obtain ⟨a,ha,e,he,ea,ne⟩ := essK _ hv nv
  have nE : e ≠ E 1 := fun eqn => ne (eqn ▸ K.map_zero h hE hV)
  obtain ⟨b,hb,x,hx,eb,nx⟩ := essJ _ he nE
  refine ⟨_,h.bin_mem ring.mul_func ha hb,x,hx,?_,?_⟩
  · rw [hV.mul_smul _ hb _ ha _ hv,ea,← K.map_smul _ hb _ he,eb,h.compose_value J.func hx]
  · rw [h.compose_value J.func hx]
    intro eqn
    exact nx (inj _ (h.value_mem J.func hx) _ hE.zero_mem (eqn.trans (K.map_zero h hE hV).symm))

private theorem ExactSequence.coset_coordinates {Q : Fields M} {q : M}
    (seq : ExactSequence h (R 0) X E Q j q) (hE : RightModule h R E) (hQ : RightModule h R Q) :
    ∃ p, IsFunction r (E 0) (X 0) p ∧ ∀ u, r u (E 0) → ∀ v, r v (E 0) →
      h.value q u = h.value q v → h.value p u = h.value p v → u = v := by
  obtain ⟨_,s,_,rs⟩ := h.equation_table (h.classMap_const (E 0))
    ((h.classMap_const q).apply h h.classMap_second) h.classMap_first (Q 0)
    (fun x hx => by simpa using seq.surjective x hx)
  have rep (x : M) (hx : r x (Q 0)) : r (h.value s x) (E 0) ∧ h.value q (h.value s x) = x := by simpa using rs _ hx
  let f (z : M) := h.bin (E 2) (h.value j (h.second z)) (h.value s (h.value q (h.first z)))
  have cf : h.ClassMap f := ((h.classMap_const (E 2)).apply h ((h.classMap_const j).apply h h.classMap_second)).apply h
    ((h.classMap_const s).apply h ((h.classMap_const q).apply h h.classMap_first))
  obtain ⟨_,p,fp,ep⟩ := h.equation_table (h.classMap_const (X 0)) h.classMap_first cf (E 0) (fun x hx => by
    have z := rep _ (h.value_mem seq.right.func hx)
    obtain ⟨b,hb,_⟩ := seq.difference hE hQ hx z.1 z.2.symm
    exact ⟨b,hb.1,by simpa [f] using hb.2⟩)
  have decomp (x : M) (hx : r x (E 0)) : r (h.value p x) (X 0) ∧
      x = h.bin (E 2) (h.value j (h.value p x)) (h.value s (h.value q x)) := by simpa [f] using ep _ hx
  refine ⟨p,h.IsFunction_of_values fp (fun x hx => (decomp _ hx).1),fun u hu v hv qs ps => ?_⟩
  exact (decomp u hu).2.trans (by rw [qs,ps]; exact (decomp v hv).2.symm)

/-- Every essential extension E of X admits an internal injection into the function set X^R. -/
theorem Essential.bound (ring : RingAxioms h R) (hX : RightModule h R X) (hE : RightModule h R E)
    (J : Linear h (R 0) X E j)
    (inj : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value j x = h.value j y → x = y)
    (ess : Essential h R X E j) :
    ∃ t, IsFunction r (E 0) (h.functions (R 0) (X 0)) t ∧
      ∀ u, r u (E 0) → ∀ v, r v (E 0) → h.value t u = h.value t v → u = v := by
  obtain ⟨Q,q,hQ,seq⟩ := cokernel_exact ring hX hE J inj
  obtain ⟨p,fp,coord⟩ := seq.coset_coordinates hE hQ
  have cf := (h.classMap_const p).apply h (((h.classMap_const (E 3)).apply h h.classMap_second).apply h h.classMap_first)
  obtain ⟨t,ft,et⟩ := cf.curry (X := E 0) (Y := R 0) (Z := X 0)
    (fun e he a ha => by simpa using h.value_mem fp (h.bin_mem hE.smul_func ha he))
  have ev (e : M) (he : r e (E 0)) (a : M) (ha : r a (R 0)) : h.bin t e a = h.value p (h.bin (E 3) a e) := by simpa using et e he a ha
  refine ⟨t,ft,fun u hu v hv eqn => ?_⟩
  obtain ⟨d,hd,ed⟩ := hE.difference hu hv
  by_contra ne
  have nd : d ≠ E 1 := fun e => ne (ed.trans (e ▸ hE.zero_add _ hv))
  obtain ⟨a,ha,x,hx,ax,nx⟩ := ess d hd nd
  have eqmul : h.bin (E 3) a u = h.bin (E 2) (h.value j x) (h.bin (E 3) a v) := by
    rw [ed,hE.smul_add _ ha _ hd _ hv,ax]
  have au := h.bin_mem hE.smul_func ha hu
  have av := h.bin_mem hE.smul_func ha hv
  have jx := h.value_mem J.func hx
  have qs : h.value q (h.bin (E 3) a u) = h.value q (h.bin (E 3) a v) := by
    rw [eqmul,seq.right.map_add _ jx _ av,(seq.exact _ jx).2 ⟨x,hx,rfl⟩,hQ.zero_add _ (h.value_mem seq.right.func av)]
  have ps := (ev u hu a ha).symm.trans ((congrArg (fun z => h.value z a) eqn).trans (ev v hv a ha))
  have eq' := coord _ au _ av qs ps
  exact nx (hE.add_right_cancel jx hE.zero_mem av (eqmul.symm.trans (eq'.trans (hE.zero_add _ av).symm)))

end InternalModule
end Cotorsion.GBC
