import WvpCpc.GBC.TwoPointFibers
import WvpCpc.GBC.AdicCardinality
import WvpCpc.GBC.AdicApproximation

namespace Cotorsion.GBC.InternalPadic
open Wilson InverseSystem.Material InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

private theorem coefficients_zero {R : Type*} [CommRing R] [IsDomain R] (a b c x y z : R)
    (px : a*x*x+b*x+c=0) (py : a*y*y+b*y+c=0) (pz : a*z*z+b*z+c=0)
    (xz : x≠z) (yz : y≠z) (xy : x≠y) : a=0 ∧ b=0 ∧ c=0 := by
  have elim (t : R) (ht : a*t*t+b*t+c=0) (ne : t≠z) : a*(t+z)+b=0 := by
    have e : (t-z)*(a*(t+z)+b)=0 := by linear_combination ht-pz
    exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 ne)
  have ac : a*(x-y)=0 := by linear_combination elim x px xz-elim y py yz
  have az := (mul_eq_zero.1 ac).resolve_right (sub_ne_zero.2 xy)
  have bz : b=0 := by simpa [az] using elim x px xz
  exact ⟨az,bz,by simpa [az,bz] using pz⟩

def quadraticValue (a b c x : M) :=
  let m := h.bin (multiplication N)
  let s := h.bin (addition N)
  s (s (m (m a x) x) (m b x)) c

theorem quadraticValue_class {a b c x : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b)
    (cc : h.ClassMap c) (cx : h.ClassMap x) : h.ClassMap (fun u => quadraticValue N (a u) (b u) (c u) (x u)) :=
  let mul {i j : M → M} (ci : h.ClassMap i) (cj : h.ClassMap j) := ((h.classMap_const (multiplication N)).apply h ci).apply h cj
  let add {i j : M → M} (ci : h.ClassMap i) (cj : h.ClassMap j) := ((h.classMap_const (addition N)).apply h ci).apply h cj
  add (add (mul (mul ca cx) cx) (mul cb cx)) cc

theorem quadraticValue_eq (a b c x : Pad N) :
    quadraticValue N a.1 b.1 c.1 x.1=(a*x*x+b*x+c).1 := rfl

/-- For a coded family of fewer than continuum many nonzero quadratics, some 2-adic integer is a root of none of the quadratics. -/
theorem exists_avoiding_quadratics {D : M} {a b c : M → M}
    (ca : h.ClassMap a) (cb : h.ClassMap b) (cc : h.ClassMap c)
    (pa : ∀ d, r d D → r (a d) (completion N)) (pb : ∀ d, r d D → r (b d) (completion N))
    (pc : ∀ d, r d D → r (c d) (completion N))
    (small : ∀ f, ¬ Injection h (h.powerSet N.set) (h.product D N.set) f) :
    ∃ x : Pad N, ∀ d, r d D → quadraticValue N (a d) (b d) (c d) x.1=(0 : Pad N).1 →
      a d=(0 : Pad N).1 ∧ b d=(0 : Pad N).1 ∧ c d=(0 : Pad N).1 := by
  classical
  letI : IsDomain (Pad N) := integral_domain N
  by_contra! fail
  let z := (0 : Pad N).1
  let C := {p | quadraticValue N (a (h.first p)) (b (h.first p)) (c (h.first p)) (h.second p)=z ∧
    ¬(a (h.first p)=z ∧ b (h.first p)=z ∧ c (h.first p)=z)}
  let a' := h.classMap_first.comp h ca
  let b' := h.classMap_first.comp h cb
  let c' := h.classMap_first.comp h cc
  let cz := h.classMap_const z
  have cC : C ∈ classes := h.class_conj ((quadraticValue_class N a' b' c' h.classMap_second).equalizer h cz)
    (h.class_neg (h.class_conj (a'.equalizer h cz) (h.class_conj (b'.equalizer h cz) (c'.equalizer h cz))))
  have rel (d x : M) : h.opair d x ∈ C ↔ quadraticValue N (a d) (b d) (c d) x=z ∧ ¬(a d=z ∧ b d=z ∧ c d=z) := by simp [C]
  have cover (x : M) (hx : r x (completion N)) : ∃ d, r d D ∧ h.opair d x ∈ C := by
    obtain ⟨d,hd,px,bad⟩ := fail (⟨x,hx⟩ : Pad N)
    exact ⟨d,hd,(rel d x).2 ⟨px,by simpa only [z,not_and] using bad⟩⟩
  obtain ⟨f,fi⟩ := N.injection_of_fibers_two D (completion N) cC cover (fun d hd x hx px y hy py t ht pt xt yt => by
    by_contra xy
    let A : Pad N := ⟨a d,pa _ hd⟩
    let B : Pad N := ⟨b d,pb _ hd⟩
    let K : Pad N := ⟨c d,pc _ hd⟩
    have root (x : M) (hx : r x (completion N)) (px : h.opair d x ∈ C) :
        A*(⟨x,hx⟩ : Pad N)*⟨x,hx⟩+B*⟨x,hx⟩+K=0 := Subtype.ext ((rel _ _).1 px).1
    obtain ⟨ae,be,ce⟩ := coefficients_zero A B K _ _ _ (root _ hx px) (root _ hy py) (root _ ht pt)
      (fun e => xt (congrArg Subtype.val e)) (fun e => yt (congrArg Subtype.val e)) (fun e => xy (congrArg Subtype.val e))
    exact ((rel _ _).1 px).2 ⟨congrArg Subtype.val ae,congrArg Subtype.val be,congrArg Subtype.val ce⟩)
  obtain ⟨g,gi⟩ := continuum_le N
  exact small _ (gi.then_inj fi)

/-- For an internally countable subset of the completion, some 2-adic
integer is a root of no nonzero quadratic over the subset. -/
theorem exists_avoiding_countable {S f : M} (sub : SubsetOf r S (completion N)) (j : Injection h S N.set f) :
    ∃ x : Pad N, ∀ a b c : Pad N, r a.1 S → r b.1 S → r c.1 S →
      a*x*x+b*x+c=0 → a=0 ∧ b=0 ∧ c=0 := by
  let D := h.product (h.product S S) S
  let a := h.first ∘ h.first
  let b := h.second ∘ h.first
  let c := h.second
  have coeffs {d : M} (hd : r d D) : r (a d) S ∧ r (b d) S ∧ r (c d) S := by
    obtain ⟨w,hw,z,hz,rfl⟩ := h.mem_product.1 hd
    obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hw
    simp [a,b,c,hx,hy,hz]
  obtain ⟨p,pω⟩ := N.product_injection
  obtain ⟨v,v₂⟩ := j.prod_map j
  obtain ⟨u,v₃⟩ := (v₂.then_inj pω).prod_map j
  have natId : Injection h N.set N.set (h.identity N.set) := ⟨h.identity_function _,fun _ hx _ hy eq =>
    (h.identity_value hx).symm.trans (eq.trans (h.identity_value hy))⟩
  obtain ⟨k,v₄⟩ := (v₃.then_inj pω).prod_map natId
  obtain ⟨x,H⟩ := exists_avoiding_quadratics N (D:=D) (a:=a) (b:=b) (c:=c)
    (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second
    (fun _ hd => sub _ (coeffs hd).1) (fun _ hd => sub _ (coeffs hd).2.1) (fun _ hd => sub _ (coeffs hd).2.2)
    (fun _ inj => ModelOps.not_injection_power_self h N.set _ (inj.then_inj (v₄.then_inj pω)))
  refine ⟨x,fun s t u hs ht hu eq => ?_⟩
  let d := h.opair (h.opair s.1 t.1) u.1
  have hd : r d D := h.pair_mem_product.2 ⟨h.pair_mem_product.2 ⟨hs,ht⟩,hu⟩
  have q := H d hd
  simp only [d,a,b,c,Function.comp_apply,h.first_pair,h.second_pair] at q
  obtain ⟨sa,ta,ua⟩ := q ((quadraticValue_eq N _ _ _ _).trans (congrArg Subtype.val eq))
  exact ⟨Subtype.ext sa,Subtype.ext ta,Subtype.ext ua⟩

/-- The elements 1, x, x² are linearly independent over the internal integers. -/
theorem exists_independent_square :
    ∃ x : Pad N, ∀ a b c : Element N,
      integerHom N a*x*x+integerHom N b*x+integerHom N c=0 → a=0 ∧ b=0 ∧ c=0 := by
  let Z := carrier N
  let Q := h.quotientMap (pairs N) (equivalence N)
  have q : Surjection h (h.product N.set N.set) Z Q := by
    refine ⟨h.quotientMap_function _ _,fun z hz => ?_⟩
    obtain ⟨t,rfl⟩ := InternalInteger.represents N hz
    exact ⟨_,encode_mem N t,h.quotientMap_value (encode_mem N t)⟩
  obtain ⟨_,j,_⟩ := q.section_injection
  obtain ⟨_,k⟩ := N.product_injection
  let E (a : M) := h.relationClass (sequences N) (relation N) (h.table h.first h.classMap_first a N.set)
  have ce : h.ClassMap E := h.classMap_relationClass (h.classMap_const _) (h.classMap_const _)
    (h.classMap_first.table h (h.classMap_const N.set))
  have ev (a : Element N) : E a.1=(integerHom N a).1 := rfl
  let S := h.classImage ce Z
  have inc (a : Element N) : r (integerHom N a).1 S := (h.mem_classImage ce _ _).2 ⟨a.1,a.2,ev a⟩
  have sub (a : M) (ha : r a S) : r a (completion N) := by
    obtain ⟨i,hi,rfl⟩ := (h.mem_classImage ce _ _).1 ha
    exact (integerHom N (⟨i,hi⟩ : Element N)).2
  obtain ⟨_,f,ff,val,_⟩ := ce.onSet h Z
  have onto : Surjection h Z S f := by
    refine ⟨h.IsFunction_of_values ff (fun a ha => val _ ha ▸ (h.mem_classImage ce _ _).2 ⟨a,ha,rfl⟩),fun y hy => ?_⟩
    obtain ⟨a,ha,rfl⟩ := (h.mem_classImage ce _ _).1 hy
    exact ⟨a,ha,val _ ha⟩
  obtain ⟨_,l,_⟩ := onto.section_injection
  obtain ⟨x,avoid⟩ := exists_avoiding_countable N sub ((l.then_inj j).then_inj k)
  refine ⟨x,fun a b c eq => ?_⟩
  obtain ⟨a₀,b₀,c₀⟩ := avoid _ _ _ (inc a) (inc b) (inc c) eq
  exact ⟨integerHom_injective N (a₀.trans (map_zero _).symm),integerHom_injective N (b₀.trans (map_zero _).symm),
    integerHom_injective N (c₀.trans (map_zero _).symm)⟩

end
end Cotorsion.GBC.InternalPadic
