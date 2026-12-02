import WvpCpc.GBC.AdicCompletion

namespace Cotorsion.GBC.InternalPadic
open Wilson InverseSystem.Material InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

private structure Operation where
  table : M
  func : IsFunction r (carrier N) (h.functions (carrier N) (carrier N)) table
  op : Element N → Element N → Element N
  value : ∀ a b, h.bin table a.1 b.1=(op a b).1
  compatible : ∀ d a b x y : Element N, d ∣ x-a → d ∣ y-b → d ∣ op x y-op a b

private def plus : Operation N where
  table := add N
  func := add_function N
  op := (· + ·)
  value _ _ := rfl
  compatible d a b x y ax by' := by convert dvd_add ax by' using 1; ring

private def times : Operation N where
  table := mul N
  func := mul_function N
  op := (· * ·)
  value _ _ := rfl
  compatible d a b x y ax by' := by
    have m := dvd_add (dvd_mul_of_dvd_left ax y) (dvd_mul_of_dvd_right by' a)
    convert m using 1
    ring

namespace Operation
variable {N} (o : Operation N)
private def point (p : M) := h.bin o.table (h.value (h.first (h.first p)) (h.second p)) (h.value (h.second (h.first p)) (h.second p))
private theorem point_class : h.ClassMap o.point :=
  ((h.classMap_const o.table).apply h ((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second)).apply h
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)
private def row (p : M) := h.table o.point o.point_class p N.set
private theorem row_class : h.ClassMap o.row := o.point_class.table h (h.classMap_const N.set)

private theorem row_val (x y : Seq N) (n : N.Element) : h.value (o.row (h.opair x.1 y.1)) n.1=(o.op (atIndex N x n) (atIndex N y n)).1 := by
  simpa only [row,point,h.table_val _ _ _ _ n.2,h.first_pair,h.second_pair] using o.value (atIndex N x n) (atIndex N y n)

private def combine (x y : Seq N) : Seq N := by
  refine ⟨o.row (h.opair x.1 y.1),?_⟩
  obtain ⟨_,t,_⟩ := h.table_function o.point_class (h.opair x.1 y.1) N.set
  refine (mem_sequences N).2 ⟨h.IsFunction_of_values t (fun n hn => o.row_val x y ⟨n,hn⟩ ▸ (o.op (atIndex N x ⟨n,hn⟩) (atIndex N y ⟨n,hn⟩)).2),?_⟩
  intro n hn m hm lt
  rw [o.row_val x y ⟨n,hn⟩,o.row_val x y ⟨m,hm⟩]
  exact (congruent_iff N ⟨n,hn⟩ _ _).2 (o.compatible _ _ _ _ _ (coherent N x ⟨n,hn⟩ ⟨m,hm⟩ lt) (coherent N y ⟨n,hn⟩ ⟨m,hm⟩ lt))

private theorem combine_val (x y : Seq N) (n : N.Element) : atIndex N (o.combine x y) n=o.op (atIndex N x n) (atIndex N y n) := Subtype.ext (o.row_val x y n)

private theorem respects (x y a b : Seq N) (xa : ofSeq N x=ofSeq N a) (yb : ofSeq N y=ofSeq N b) :
    ofSeq N (o.combine x y)=ofSeq N (o.combine a b) := (ofSeq_eq N _ _).2 (fun n => by
  rw [o.combine_val,o.combine_val]
  exact o.compatible _ _ _ _ _ ((ofSeq_eq N _ _).1 xa n) ((ofSeq_eq N _ _).1 yb n))

private theorem desc_exists : ∃ m, IsFunction r (completion N) (h.functions (completion N) (completion N)) m ∧
    ∀ x y : Seq N, h.bin m (ofSeq N x) (ofSeq N y)=ofSeq N (o.combine x y) := by
  obtain ⟨t,tF,tv⟩ := o.row_class.curry (X:=sequences N) (Y:=sequences N) (Z:=sequences N) (fun x hx y hy => (o.combine ⟨x,hx⟩ ⟨y,hy⟩).2)
  let q := h.quotientMap (sequences N) (relation N)
  have qF := h.quotientMap_function (sequences N) (relation N)
  have ev (x : Seq N) : h.value q x.1=ofSeq N x := h.quotientMap_value x.2
  have onto (z : M) (hz : r z (completion N)) : ∃ x, r x (sequences N) ∧ h.value q x=z := by
    obtain ⟨x,rfl⟩ := represents N hz
    exact ⟨_,x.2,ev x⟩
  have val (x y : Seq N) : h.value q (h.bin t x.1 y.1)=ofSeq N (o.combine x y) := (congrArg (h.value q) (tv _ x.2 _ y.2)).trans (ev (o.combine x y))
  obtain ⟨m,ff,v⟩ := h.binary_desc qF onto qF onto qF tF (fun x hx y hy a ha b hb ex ey =>
    (val ⟨x,hx⟩ ⟨y,hy⟩).trans ((o.respects ⟨x,hx⟩ ⟨y,hy⟩ ⟨a,ha⟩ ⟨b,hb⟩ ((ev ⟨x,hx⟩).symm.trans (ex.trans (ev ⟨a,ha⟩))) ((ev ⟨y,hy⟩).symm.trans (ey.trans (ev ⟨b,hb⟩)))).trans (val ⟨a,ha⟩ ⟨b,hb⟩).symm))
  exact ⟨m,ff,fun x y => by rw [← ev x,← ev y,v _ x.2 _ y.2,val]⟩

end Operation

def addition := (plus N).desc_exists.choose
def multiplication := (times N).desc_exists.choose
theorem addition_function : IsFunction r (completion N) (h.functions (completion N) (completion N)) (addition N) := (plus N).desc_exists.choose_spec.1
theorem multiplication_function : IsFunction r (completion N) (h.functions (completion N) (completion N)) (multiplication N) := (times N).desc_exists.choose_spec.1

abbrev Pad := {x : M // r x (completion N)}
def quotient (x : Seq N) : Pad N := ⟨ofSeq N x,ofSeq_mem N x⟩
def integer (x : Element N) : Pad N := quotient N (const N x)

instance : Add (Pad N) := ⟨fun x y => ⟨_,h.bin_mem (addition_function N) x.2 y.2⟩⟩
instance : Mul (Pad N) := ⟨fun x y => ⟨_,h.bin_mem (multiplication_function N) x.2 y.2⟩⟩
instance : Zero (Pad N) := ⟨integer N 0⟩
instance : One (Pad N) := ⟨integer N 1⟩
instance : Neg (Pad N) := ⟨fun x => integer N (-1)*x⟩

theorem quotient_surj (p : Pad N) : ∃ x : Seq N, p=quotient N x := by
  obtain ⟨x,e⟩ := represents N p.2
  exact ⟨x,Subtype.ext e⟩

private theorem quotient_ext (x y : Seq N) (eq : ∀ n, atIndex N x n=atIndex N y n) : quotient N x=quotient N y :=
  Subtype.ext ((ofSeq_eq N _ _).2 (fun n => by rw [eq n]; simp))

private theorem quotient_add (x y : Seq N) : quotient N x+quotient N y=quotient N ((plus N).combine x y) :=
  Subtype.ext ((plus N).desc_exists.choose_spec.2 x y)
private theorem quotient_mul (x y : Seq N) : quotient N x*quotient N y=quotient N ((times N).combine x y) :=
  Subtype.ext ((times N).desc_exists.choose_spec.2 x y)

instance : CommRing (Pad N) := CommRing.ofMinimalAxioms (by
  intro x y z
  obtain ⟨a,rfl⟩ := quotient_surj N x
  obtain ⟨b,rfl⟩ := quotient_surj N y
  obtain ⟨c,rfl⟩ := quotient_surj N z
  simp only [quotient_add]
  exact quotient_ext N _ _ (fun n => by simp only [Operation.combine_val,plus]; apply add_assoc)) (by
  intro x
  obtain ⟨a,rfl⟩ := quotient_surj N x
  change quotient N (const N 0)+quotient N a=_
  rw [quotient_add]
  exact quotient_ext N _ _ (fun n => by simp [Operation.combine_val,plus])) (by
  intro x
  obtain ⟨a,rfl⟩ := quotient_surj N x
  change (quotient N (const N (-1))*quotient N a)+quotient N a=quotient N (const N 0)
  rw [quotient_mul,quotient_add]
  exact quotient_ext N _ _ (fun n => by simp [Operation.combine_val,times,plus])) (by
  intro x y z
  obtain ⟨a,rfl⟩ := quotient_surj N x
  obtain ⟨b,rfl⟩ := quotient_surj N y
  obtain ⟨c,rfl⟩ := quotient_surj N z
  simp only [quotient_mul]
  exact quotient_ext N _ _ (fun n => by simp only [Operation.combine_val,times]; apply mul_assoc)) (by
  intro x y
  obtain ⟨a,rfl⟩ := quotient_surj N x
  obtain ⟨b,rfl⟩ := quotient_surj N y
  simp only [quotient_mul]
  exact quotient_ext N _ _ (fun n => by simp only [Operation.combine_val,times]; apply _root_.mul_comm)) (by
  intro x
  obtain ⟨a,rfl⟩ := quotient_surj N x
  change quotient N (const N 1)*quotient N a=_
  rw [quotient_mul]
  exact quotient_ext N _ _ (fun n => by simp [Operation.combine_val,times])) (by
  intro x y z
  obtain ⟨a,rfl⟩ := quotient_surj N x
  obtain ⟨b,rfl⟩ := quotient_surj N y
  obtain ⟨c,rfl⟩ := quotient_surj N z
  simp only [quotient_add,quotient_mul]
  exact quotient_ext N _ _ (fun n => by simp only [Operation.combine_val,times,plus]; apply mul_add))

theorem quotient_zero_iff (x : Seq N) : quotient N x=0 ↔ ∀ k, power N k ∣ atIndex N x k := by
  have hz := ofSeq_eq N (const N 0) x
  simp only [atIndex_const,sub_zero] at hz
  exact ⟨fun e => hz.1 (congrArg Subtype.val e.symm),fun d => Subtype.ext (hz.2 d).symm⟩

theorem quotient_mul_zero_iff (x y : Seq N) : quotient N x*quotient N y=0 ↔ ∀ k, power N k ∣ atIndex N x k*atIndex N y k := by
  rw [quotient_mul,quotient_zero_iff]
  simp only [Operation.combine_val,times]

def integerHom : Element N →+* Pad N where
  toFun := integer N
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := (quotient_ext N _ ((plus N).combine (const N a) (const N b)) (fun n => by simp [Operation.combine_val,plus])).trans (quotient_add N _ _).symm
  map_mul' a b := (quotient_ext N _ ((times N).combine (const N a) (const N b)) (fun n => by simp [Operation.combine_val,times])).trans (quotient_mul N _ _).symm

theorem linear_eq_iff (x y : Seq N) (a b : Element N) :
    quotient N x=integerHom N a+integerHom N b*quotient N y ↔ ∀ n, power N n ∣ (a+b*atIndex N y n)-atIndex N x n := by
  change quotient N x=quotient N (const N a)+quotient N (const N b)*quotient N y ↔ _
  rw [quotient_mul,quotient_add,Subtype.ext_iff]
  exact (ofSeq_eq N x _).trans (by simp only [Operation.combine_val,plus,times,atIndex_const])

theorem integerHom_injective : Function.Injective (integerHom N) := fun _ _ e => ofInteger_injective N (congrArg Subtype.val e)

def fields : RingFields M := ![completion N,ofInteger N 0,ofInteger N 1,addition N,multiplication N]

theorem ring : RingAxioms h (fields N) := by
  refine ⟨⟨(0 : Pad N).2,addition_function N,?_,?_,?_,?_⟩,(1 : Pad N).2,multiplication_function N,?_,?_,?_,?_,?_⟩
  · exact fun a ha b hb c hc => congrArg Subtype.val (add_assoc (⟨a,ha⟩ : Pad N) ⟨b,hb⟩ ⟨c,hc⟩)
  · exact fun a ha => congrArg Subtype.val (zero_add (⟨a,ha⟩ : Pad N))
  · intro a ha
    let x : Pad N := ⟨a,ha⟩
    exact ⟨(-x).1,(-x).2,congrArg Subtype.val (neg_add_cancel x)⟩
  · exact fun a ha b hb => congrArg Subtype.val (add_comm (⟨a,ha⟩ : Pad N) ⟨b,hb⟩)
  · exact fun a ha b hb c hc => congrArg Subtype.val (mul_assoc (⟨a,ha⟩ : Pad N) ⟨b,hb⟩ ⟨c,hc⟩)
  · exact fun a ha => congrArg Subtype.val (one_mul (⟨a,ha⟩ : Pad N))
  · exact fun a ha => congrArg Subtype.val (mul_one (⟨a,ha⟩ : Pad N))
  · exact fun a ha b hb c hc => congrArg Subtype.val (mul_add (⟨a,ha⟩ : Pad N) ⟨b,hb⟩ ⟨c,hc⟩)
  · exact fun a ha b hb c hc => congrArg Subtype.val (add_mul (⟨a,ha⟩ : Pad N) ⟨b,hb⟩ ⟨c,hc⟩)

end
end Cotorsion.GBC.InternalPadic
