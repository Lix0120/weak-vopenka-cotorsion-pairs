import WvpCpc.GBC.IntegerRing

namespace Cotorsion.GBC.InternalModule.Additive
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {U z o : M} (A : Additive h U z o)
noncomputable section

include A in
private theorem neg_exists : ∃ f, IsFunction r U U f ∧ ∀ x, r x U → h.bin o (h.value f x) x = z := by
  have c := ((h.classMap_const o).apply h h.classMap_second).apply h h.classMap_first
  obtain ⟨_,f,ft,ev⟩ := h.equation_table (h.classMap_const U) c (h.classMap_const z) U (fun x hx => by
    obtain ⟨y,hy,e⟩ := A.inverse x hx
    exact ⟨y,hy,by simpa [Model.bin] using e⟩)
  exact ⟨f,h.IsFunction_of_values ft (fun x hx => (ev x hx).1),fun x hx => by simpa [Model.bin] using (ev x hx).2⟩

def negMap := A.neg_exists.choose
theorem negMap_function : IsFunction r U U A.negMap := A.neg_exists.choose_spec.1

/-- The points of an internal abelian group, with the internal operations. -/
def Element (_ : Additive h U z o) := {x : M // r x U}

instance : Zero A.Element := ⟨⟨z,A.zero_mem⟩⟩
instance : Add A.Element := ⟨fun x y => ⟨h.bin o x.1 y.1,h.bin_mem A.add_func x.2 y.2⟩⟩
instance : Neg A.Element := ⟨fun x => ⟨h.value A.negMap x.1,h.value_mem A.negMap_function x.2⟩⟩
instance : AddCommGroup A.Element := by
  letI : AddGroup A.Element := AddGroup.ofLeftAxioms (fun a b c => Subtype.ext (A.assoc _ a.2 _ b.2 _ c.2))
    (fun a => Subtype.ext (A.zero_add _ a.2)) (fun a => Subtype.ext (A.neg_exists.choose_spec.2 _ a.2))
  exact {add_comm := fun a b => Subtype.ext (A.comm _ a.2 _ b.2)}

variable (N : NaturalNumbers h)
include A in
private theorem action_exists : ∃ f, IsFunction r N.set (h.functions U U) f ∧ (∀ x, r x U → h.bin f h.emptySet x = z) ∧
    ∀ n, r n N.set → ∀ x, r x U → h.bin f (h.successor n) x = h.bin o x (h.bin f n x) := by
  obtain ⟨_,f₀,hf,ef,_⟩ := (h.classMap_const z).onSet h U
  have init (x : M) (hx : r x U) : h.value f₀ x = z := ef x hx
  have hf₀ := h.IsFunction_of_values hf (fun x hx => init x hx ▸ A.zero_mem)
  let cg := ((h.classMap_const o).apply h h.classMap_first).apply h h.classMap_second
  obtain ⟨f,F,zf,s⟩ := N.recursion_with_parameter hf₀ cg (fun a ha b hb => by simpa [Model.bin] using h.bin_mem A.add_func ha hb)
  exact ⟨f,F,fun x hx => (zf x hx).trans (init x hx),fun n hn x hx => by simpa [Model.bin] using s n hn x hx⟩

def multiples := (A.action_exists N).choose
theorem multiples_function : IsFunction r N.set (h.functions U U) (A.multiples N) := (A.action_exists N).choose_spec.1
def scale (n : N.Element) (x : A.Element) : A.Element := ⟨h.bin (A.multiples N) n.1 x.1,h.bin_mem (A.multiples_function N) n.2 x.2⟩

theorem scale_zero (x : A.Element) : A.scale N 0 x = 0 := Subtype.ext ((A.action_exists N).choose_spec.2.1 x.1 x.2)

private def succ (n : N.Element) : N.Element := ⟨_,N.succ n.2⟩
private theorem scale_succ (n : N.Element) (x : A.Element) : A.scale N (succ N n) x = x + A.scale N n x :=
  Subtype.ext ((A.action_exists N).choose_spec.2.2 _ n.2 _ x.2)

private def Represents {B : M} (f : N.Element → {y : M // r y B}) :=
  ∃ G : M → M, h.ClassMap G ∧ ∀ n, (f n).1 = G n.1

private theorem induction {f g : N.Element → A.Element} (cf : Represents N (B:=U) f) (cg : Represents N (B:=U) g) (z₀ : f 0 = g 0)
    (step : ∀ i, f i = g i → f (succ N i) = g (succ N i)) (n : N.Element) : f n = g n := by
  obtain ⟨F,cF,eF⟩ := cf
  obtain ⟨G,cG,eG⟩ := cg
  have eq := N.induction_eq cF cG ((eF 0).symm.trans ((congrArg Subtype.val z₀).trans (eG 0))) (fun i hi ih => by
    let k : N.Element := ⟨i,hi⟩
    have ek : f k = g k := Subtype.ext ((eF k).trans (ih.trans (eG k).symm))
    exact (eF (succ N k)).symm.trans ((congrArg Subtype.val (step k ek)).trans (eG (succ N k)))) n.1 n.2
  exact Subtype.ext ((eF n).trans (eq.trans (eG n).symm))

private theorem rep_const {B : M} (x : {y : M // r y B}) : Represents N (fun _ => x) := ⟨_,h.classMap_const x.1,fun _ => rfl⟩
private theorem rep_id : Represents N (B:=N.set) (fun x => x) := ⟨_,h.classMap_id,fun _ => rfl⟩
private theorem rep_op {B D F t : M} {x : N.Element → {a : M // r a B}} {y : N.Element → {a : M // r a D}}
    {z : N.Element → {a : M // r a F}} (cx : Represents N x) (cy : Represents N y) (e : ∀ k, (z k).1 = h.bin t (x k).1 (y k).1) : Represents N z := by
  obtain ⟨f,cf,ef⟩ := cx
  obtain ⟨g,cg,eg⟩ := cy
  exact ⟨_,((h.classMap_const t).apply h cf).apply h cg,fun k => by simpa only [ef k,eg k] using e k⟩

private theorem rep_scale {x : N.Element → N.Element} {y : N.Element → A.Element}
    (cx : Represents N (B:=N.set) x) (cy : Represents N (B:=U) y) : Represents N (B:=U) (fun k => A.scale N (x k) (y k)) :=
  rep_op N (t:=A.multiples N) cx cy (fun _ => rfl)
private theorem rep_add {x y : N.Element → A.Element} (cx : Represents N (B:=U) x) (cy : Represents N (B:=U) y) :
    Represents N (B:=U) (fun k => x k + y k) := rep_op N (t:=o) cx cy (fun _ => rfl)
private theorem rep_natAdd {x y : N.Element → N.Element} (cx : Represents N (B:=N.set) x) (cy : Represents N (B:=N.set) y) :
    Represents N (B:=N.set) (fun k => x k + y k) := rep_op N (t:=N.addition) cx cy (fun _ => rfl)
private theorem rep_natMul {x y : N.Element → N.Element} (cx : Represents N (B:=N.set) x) (cy : Represents N (B:=N.set) y) :
    Represents N (B:=N.set) (fun k => x k * y k) := rep_op N (t:=N.multiplication) cx cy (fun _ => rfl)

theorem scale_plus (n m : N.Element) (x : A.Element) : A.scale N (n+m) x = A.scale N n x + A.scale N m x := by
  apply A.induction N (A.rep_scale N (rep_natAdd N (rep_id N) (rep_const N m)) (rep_const N x))
    (A.rep_add N (A.rep_scale N (rep_id N) (rep_const N x)) (rep_const N (A.scale N m x))) _ _ n
  · change A.scale N (0+m) x = A.scale N 0 x + _
    rw [_root_.zero_add,A.scale_zero,_root_.zero_add]
  · intro k ih
    change A.scale N (k+m) x = A.scale N k x + A.scale N m x at ih
    change A.scale N (succ N k + m) x = A.scale N (succ N k) x + _
    have e : succ N k + m = succ N (k+m) := Subtype.ext (N.succ_plus k.2 m.2)
    rw [e,A.scale_succ,A.scale_succ,ih,add_assoc]

theorem scale_add (n : N.Element) (x y : A.Element) : A.scale N n (x+y) = A.scale N n x + A.scale N n y := by
  apply A.induction N (A.rep_scale N (rep_id N) (rep_const N (x+y))) (A.rep_add N (A.rep_scale N (rep_id N) (rep_const N x))
    (A.rep_scale N (rep_id N) (rep_const N y))) _ _ n
  · change A.scale N 0 (x+y) = A.scale N 0 x + A.scale N 0 y
    simp only [A.scale_zero,_root_.add_zero]
  · intro k ih
    change A.scale N k (x+y) = A.scale N k x + A.scale N k y at ih
    change A.scale N (succ N k) (x+y) = A.scale N (succ N k) x + A.scale N (succ N k) y
    rw [A.scale_succ,A.scale_succ,A.scale_succ,ih]; ac_rfl

theorem scale_mul (n m : N.Element) (x : A.Element) : A.scale N (n*m) x = A.scale N m (A.scale N n x) := by
  apply A.induction N (A.rep_scale N (rep_natMul N (rep_id N) (rep_const N m)) (rep_const N x))
    (A.rep_scale N (rep_const N m) (A.rep_scale N (rep_id N) (rep_const N x))) _ _ n
  · have e : A.scale N m 0 = 0 := by
      have e := A.scale_add N m 0 0
      simpa using e
    change A.scale N (0*m) x = A.scale N m (A.scale N 0 x)
    rw [zero_mul,A.scale_zero,e]
  · intro k ih
    change A.scale N (k*m) x = A.scale N m (A.scale N k x) at ih
    change A.scale N (succ N k * m) x = A.scale N m (A.scale N (succ N k) x)
    have e : succ N k * m = m + k*m := Subtype.ext (N.succ_times k.2 m.2)
    rw [e,A.scale_plus,A.scale_succ,A.scale_add,ih]

/-- The usual action of the model's natural numbers on an internal abelian group. -/
instance : Module N.Element A.Element where
  smul := A.scale N
  one_smul x := (A.scale_succ N 0 x).trans (by rw [A.scale_zero,_root_.add_zero])
  mul_smul n m x := by change A.scale N (n*m) x = _; rw [mul_comm,A.scale_mul]; rfl
  smul_add := A.scale_add N
  smul_zero n := by
    change A.scale N n 0 = 0
    have e := A.scale_add N n 0 0
    simpa using e
  add_smul := A.scale_plus N
  zero_smul := A.scale_zero N

end
end Cotorsion.GBC.InternalModule.Additive
