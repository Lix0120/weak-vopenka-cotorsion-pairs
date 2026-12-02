import WvpCpc.GBC.AdicCornerAction
import WvpCpc.GBC.InternalCategoryRing
import WvpCpc.GBC.MaterialEvaluation

namespace Cotorsion.GBC.InternalPadic.CornerData
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {I θ w : M} (D : CornerData N I θ w)
noncomputable section

def endomorphisms := homs (h:=h) (carrier N) D.moduleFields D.moduleFields

structure EndomorphismRing (one : V (N:=N) (I:=I)) where
  action : M
  injective : Injection h (base (N:=N) (I:=I)) D.endomorphisms action
  surjective : Surjection h (base (N:=N) (I:=I)) D.endomorphisms action
  eval_integral : ∀ a x : V (N:=N) (I:=I), h.bin action a.1 (integral N x).1=(integral N (D.B.op a x)).1
  identity : h.value action one.1=h.identity D.group
  add : ∀ a b : V (N:=N) (I:=I), ∀ x, r x D.group → h.bin action (a+b).1 x =
    h.bin (D.moduleFields 2) (h.bin action a.1 x) (h.bin action b.1 x)
  mul : ∀ a b : V (N:=N) (I:=I), h.value action (D.B.op a b).1=h.compose (h.value action b.1) (h.value action a.1)

private theorem end_add {f g : M} (F : D.End f) (G : D.End g) :
    ∃ e, D.End e ∧ ∀ x, r x D.group → h.value e x=h.bin (D.moduleFields 2) (h.value f x) (h.value g x) := by
  let X := D.moduleFields
  let A := D.module
  let op (x : M) := h.bin (X 2) (h.value f x) (h.value g x)
  have co : h.ClassMap op := ((h.classMap_const _).apply h ((h.classMap_const f).apply h h.classMap_id)).apply h
    ((h.classMap_const g).apply h h.classMap_id)
  obtain ⟨_,e,fe,ev,_⟩ := co.onSet h (X 0)
  have out (x : M) (hx : r x (X 0)) : h.value e x=h.bin (X 2) (h.value f x) (h.value g x) := ev x hx
  have fn : IsFunction r (X 0) (X 0) e := h.IsFunction_of_values fe (fun x hx=>(out x hx).symm ▸ h.bin_mem A.add_func (h.value_mem F.func hx) (h.value_mem G.func hx))
  refine ⟨e,⟨fn,?_,?_⟩,out⟩
  · intro x hx y hy
    let X₁ : A.toAdditive.Element := ⟨h.value f x,h.value_mem F.func hx⟩
    let X₂ : A.toAdditive.Element := ⟨h.value f y,h.value_mem F.func hy⟩
    let Y₁ : A.toAdditive.Element := ⟨h.value g x,h.value_mem G.func hx⟩
    let Y₂ : A.toAdditive.Element := ⟨h.value g y,h.value_mem G.func hy⟩
    calc
      _ = _ := out _ (h.bin_mem A.add_func hx hy)
      _ = ((X₁+X₂)+(Y₁+Y₂)).1 := congrArg₂ (h.bin (X 2)) (F.map_add x hx y hy) (G.map_add x hx y hy)
      _ = ((X₁+Y₁)+(X₂+Y₂)).1 := congrArg Subtype.val (add_add_add_comm X₁ X₂ Y₁ Y₂)
      _ = _ := congrArg₂ (h.bin (X 2)) (out x hx).symm (out y hy).symm
  · intro a ha x hx
    calc
      _ = _ := out _ (h.bin_mem A.smul_func ha hx)
      _ = _ := congrArg₂ (h.bin (X 2)) (F.map_smul a ha x hx) (G.map_smul a ha x hx)
      _ = _ := (A.smul_add a ha _ (h.value_mem F.func hx) _ (h.value_mem G.func hx)).symm
      _ = _ := congrArg (h.bin (X 3) a) (out x hx).symm

theorem exists_endomorphismRing (one : V (N:=N) (I:=I)) (left_id : ∀ x, D.B.op one x=x) (right_id : ∀ x, D.B.op x one=x)
    (assoc : ∀ x y z, D.B.op (D.B.op x y) z=D.B.op x (D.B.op y z)) : Nonempty (D.EndomorphismRing one) := by
  let A := base (N:=N) (I:=I)
  let C := {p | r (h.second p) D.endomorphisms ∧ h.value (h.second p) (integral N one).1=integralCode N (h.first p)}
  have cls : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    ((h.classMap_second.apply h (h.classMap_const _)).equalizer h (h.classMap_first.comp h (integralCode_class N)))
  have rel (a f : M) : Rel r C a f ↔ r f D.endomorphisms ∧ h.value f (integral N one).1=integralCode N a := by simp [C,h.rel_iff]
  obtain ⟨g,cg,unique⟩ := h.choiceMap cls
  have chosen (a : V (N:=N) (I:=I)) : D.End (g a.1) ∧ h.value (g a.1) (integral N one).1=(integral N a).1 := by
    obtain ⟨f,F,eq⟩ := D.extend_commuting (D.B.op a) (D.B.right a) (fun x y => (assoc a x y).symm)
    have e := (eq one).trans (congrArg (fun v=> (integral N v).1) (right_id a))
    have z := (rel _ _).1 (unique a.1 ⟨f,(rel _ _).2 ⟨mem_homs.2 F,e⟩⟩)
    exact ⟨mem_homs.1 z.1,z.2⟩
  obtain ⟨_,b,fb,bv,_⟩ := cg.onSet h A
  have act (a : V (N:=N) (I:=I)) := (bv a.1 a.2).symm ▸ (chosen a)
  have fn : IsFunction r A D.endomorphisms b := h.IsFunction_of_values fb (fun x hx => mem_homs.2 (act (⟨x,hx⟩ : V (N:=N) (I:=I))).1)
  have img (a x : V (N:=N) (I:=I)) : h.bin b a.1 (integral N x).1=(integral N (D.B.op a x)).1 := by
    have F := (act a).1
    have ao : D.restriction F one=a := integral_injective N (Subtype.ext ((congrArg Subtype.val (D.restriction_spec F one)).trans (act a).2))
    have ex := D.restriction_eq_left F one left_id x
    rw [ao] at ex
    exact (congrArg Subtype.val (D.restriction_spec F x)).symm.trans (congrArg (fun t=>(integral N t).1) ex)
  have inj : Injection h A D.endomorphisms b := ⟨fn,fun a ha t ht eq => by
    let x : V (N:=N) (I:=I) := ⟨a,ha⟩
    let y : V (N:=N) (I:=I) := ⟨t,ht⟩
    exact congrArg Subtype.val (integral_injective N (Subtype.ext ((act x).2.symm.trans ((congrArg (h.value · (integral N one).1) eq).trans (act y).2)) : integral N x=integral N y))⟩
  have onto : Surjection h A D.endomorphisms b := by
    refine ⟨fn,fun f hf => ?_⟩
    have F : D.End f := mem_homs.1 hf
    let a := D.restriction F one
    refine ⟨a.1,a.2,D.end_ext (act a).1 F (fun x=> ?_)⟩
    have eq := D.restriction_eq_left F one left_id x
    exact (img a x).trans ((congrArg (fun v=>(integral N v).1) eq).symm.trans (congrArg Subtype.val (D.restriction_spec F x)))
  refine ⟨⟨b,inj,onto,img,?_,?_,?_⟩⟩
  · have id := Linear.identity h D.moduleFields D.module
    apply D.end_ext (act one).1 id
    intro x
    exact (img one x).trans ((congrArg (fun v=>(integral N v).1) (left_id x)).trans (h.identity_value (D.integral_mem x)).symm)
  · intro a c
    obtain ⟨f,F,ev⟩ := D.end_add (act a).1 (act c).1
    have eq : h.value b (a+c).1=f := D.end_ext (act (a+c)).1 F (fun x => by
      rw [ev _ (D.integral_mem x)]
      change h.bin b (a+c).1 (integral N x).1=h.bin (h.restrictBin _ D.group D.group) _ _
      have rm (b₀ : V (N:=N) (I:=I)) : r (h.bin b b₀.1 (integral N x).1) D.group := h.value_mem (act b₀).1.func (D.integral_mem x)
      apply Eq.trans _ (h.restrictBin_value (vectorFields N I 2) (rm a) (rm c)).symm
      change h.bin b (a+c).1 (integral N x).1=h.bin (vectorFields N I 2) (h.bin b a.1 (integral N x).1) (h.bin b c.1 (integral N x).1)
      rw [img,img,img,map_add,LinearMap.add_apply,integral_add]
      rfl)
    intro x hx
    exact (congrArg (h.value · x) eq).trans (ev x hx)
  · intro a c
    have F := Linear.compose h D.module (act c).1 (act a).1
    apply D.end_ext (act (D.B.op a c)).1 F
    intro x
    rw [h.compose_value (act c).1.func (D.integral_mem x)]
    change h.bin b (D.B.op a c).1 (integral N x).1=h.bin b a.1 (h.bin b c.1 (integral N x).1)
    rw [img,img,img,assoc]

end
end Cotorsion.GBC.InternalPadic.CornerData
