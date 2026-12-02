import WvpCpc.GBC.GrothendieckCopower

namespace Cotorsion.GBC.PreadditiveCoding
open CategoryTheory InternalModule
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D : Type v} [Category.{w} D] [Preadditive D] (C : PreadditiveCoding h D)
noncomputable section
namespace Tensor
variable {C} {U : D} (X : MaterialModuleCat h (C.endRing U))
def indices := h.product (C.endRing U 0) (h.product (X.fields 0) (X.fields 0))
def triple (s x y : M) := h.opair s (h.opair x y)
theorem triple_mem (s : End U) {x y : M} (mx : r x (X.fields 0)) (my : r y (X.fields 0)) : r (triple (h:=h) (C.val s) x y) (indices X) :=
  h.pair_mem_product.2 ⟨(C.hom U U s).2,h.pair_mem_product.2 ⟨mx,my⟩⟩

private theorem index_cases {P : M → Prop} (all : ∀ (s : End U) x, r x (X.fields 0) → ∀ y, r y (X.fields 0) → P (triple (h:=h) (C.val s) x y)) {i : M} (mi : r i (indices X)) : P i := by
  obtain ⟨s,ms,p,mp,rfl⟩ := h.mem_product.1 mi
  obtain ⟨x,mx,y,my,rfl⟩ := h.mem_product.1 mp
  obtain ⟨s,rfl⟩ := C.mem_hom.1 ms
  exact all s x mx y my

def sum (s x y : M) := h.bin (X.fields 2) (h.bin (X.fields 3) s x) y
theorem sum_mem (s : End U) {x y : M} (mx : r x (X.fields 0)) (my : r y (X.fields 0)) : r (sum X (C.val s) x y) (X.fields 0) :=
  h.bin_mem X.module.add_func (h.bin_mem X.module.smul_func (C.hom U U s).2 mx) my

variable (P : C.Copower U (X.fields 0))
private def lhsCode (p : M) := h.value P.inclusions.1 (sum X (h.first p) (h.first (h.second p)) (h.second (h.second p)))
private def rhsCode (p : M) := C.add (C.object U) (C.object P.obj)
  (C.comp (C.object U) (C.object U) (C.object P.obj) (h.first p) (h.value P.inclusions.1 (h.first (h.second p)))) (h.value P.inclusions.1 (h.second (h.second p)))
private theorem lhsCode_class : h.ClassMap (lhsCode X P) :=
  (h.classMap_const _).apply h (((h.classMap_const _).apply h (((h.classMap_const _).apply h h.classMap_first).apply h (h.classMap_second.comp h h.classMap_first))).apply h (h.classMap_second.comp h h.classMap_second))
private theorem rhsCode_class : h.ClassMap (rhsCode X P) :=
  C.add_class (h.classMap_const _) (h.classMap_const _)
    (C.comp_class (h.classMap_const _) (h.classMap_const _) (h.classMap_const _) h.classMap_first ((h.classMap_const _).apply h (h.classMap_second.comp h h.classMap_first)))
    ((h.classMap_const _).apply h (h.classMap_second.comp h h.classMap_second))
private theorem lhsCode_val (s : End U) {x y : M} (mx : r x (X.fields 0)) (my : r y (X.fields 0)) :
    lhsCode X P (triple (h:=h) (C.val s) x y)=C.val (P.ι _ (sum_mem X s mx my)) := by
  simpa only [lhsCode,triple,h.first_pair,h.second_pair] using (Family.entry_val P.inclusions _ (sum_mem X s mx my)).symm
private theorem rhsCode_val (s : End U) {x y : M} (mx : r x (X.fields 0)) (my : r y (X.fields 0)) :
    rhsCode X P (triple (h:=h) (C.val s) x y)=C.val (s ≫ P.ι x mx + P.ι y my) := by
  simp only [rhsCode,triple,h.first_pair,h.second_pair]
  rw [←Family.entry_val P.inclusions _ mx,←Family.entry_val P.inclusions _ my,C.comp_eq,C.add_eq]

def lhs : C.Family U (indices X) P.obj := Family.ofClass (lhsCode_class X P) fun _ m=>index_cases X (P:=fun i=>r (lhsCode X P i) (C.homSet (C.object U) (C.object P.obj))) (fun s _ mx _ my=>
  C.mem_hom.2 ⟨_,lhsCode_val X P s mx my⟩) m
def rhs : C.Family U (indices X) P.obj := Family.ofClass (rhsCode_class X P) fun _ m=>index_cases X (P:=fun i=>r (rhsCode X P i) (C.homSet (C.object U) (C.object P.obj))) (fun s _ mx _ my=>
  C.mem_hom.2 ⟨_,rhsCode_val X P s mx my⟩) m

variable (Q : C.Copower U (indices X)) {Y : D}
theorem relations_iff (g : P.obj ⟶ Y) :
    Q.desc (lhs X P) ≫ g=Q.desc (rhs X P) ≫ g ↔
    ∀ (s : End U) x (mx : r x (X.fields 0)) y (my : r y (X.fields 0)),
      P.ι _ (sum_mem X s mx my) ≫ g=s ≫ (P.ι x mx ≫ g) + (P.ι y my ≫ g) := by
  have eql (s : End U) (x : M) (mx : r x (X.fields 0)) (y : M) (my : r y (X.fields 0)) :
      Family.entry (lhs X P) _ (triple_mem X s mx my)=P.ι _ (sum_mem X s mx my) :=
    C.val_injective ((Family.ofClass_value _ _ _ (triple_mem X s mx my)).trans (lhsCode_val X P s mx my))
  have eqr (s : End U) (x : M) (mx : r x (X.fields 0)) (y : M) (my : r y (X.fields 0)) :
      Family.entry (rhs X P) _ (triple_mem X s mx my)=s ≫ P.ι x mx + P.ι y my :=
    C.val_injective ((Family.ofClass_value _ _ _ (triple_mem X s mx my)).trans (rhsCode_val X P s mx my))
  constructor
  · intro eq s x mx y my
    have H := congrArg (fun a=> Q.ι _ (triple_mem X s mx my) ≫ a) eq
    dsimp only [] at H
    rw [← Category.assoc,← Category.assoc,Q.desc_comp,Q.desc_comp,eql s x mx y my,eqr s x mx y my,Preadditive.add_comp,Category.assoc] at H
    exact H
  · intro H
    apply Q.hom_ext
    intro i mi
    apply index_cases X (P:=fun i=>∀ m : r i (indices X), Q.ι i m ≫ Q.desc (lhs X P) ≫ g=Q.ι i m ≫ Q.desc (rhs X P) ≫ g) _ mi mi
    intro s x mx y my m
    rw [← Category.assoc,← Category.assoc,Q.desc_comp,Q.desc_comp,eql s x mx y my,eqr s x mx y my,Preadditive.add_comp,Category.assoc]
    exact H s x mx y my

end Tensor
end
end Cotorsion.GBC.PreadditiveCoding
