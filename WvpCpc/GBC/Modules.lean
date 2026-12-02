import WvpCpc.GBC.Functions
import WvpCpc.Transfer.Orthogonal
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

namespace Cotorsion.GBC
open CategoryTheory InverseSystem.Material
universe u
noncomputable section

/-- A set presentation of the scalar ring. -/
class ScalarCarrier (S : Type u) where
  carrier : ZFSet.{u}
  presentation : SetPresentation carrier S

instance (priority := 10) scalarCarrierCanonical (S : Type u) : ScalarCarrier S :=
  ⟨carrier S,SetPresentation.canonical S⟩

structure ModuleCode where
  carrier : ZFSet.{u}
  zero : ZFSet.{u}
  add : ZFSet.{u}
  smul : ZFSet.{u}

namespace ModuleCode

def code (X : ModuleCode.{u}) := ZFSet.pair (ZFSet.pair X.carrier X.zero) (ZFSet.pair X.add X.smul)

theorem code_injective : Function.Injective code.{u} := by
  rintro ⟨x,z,a,s⟩ ⟨x',z',a',s'⟩ e
  obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 e
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e₁
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 e₂
  rfl

def bin (c x y : ZFSet.{u}) := app (app c x) y

def IsLinear (s : ZFSet.{u}) (X Y : ModuleCode.{u}) (f : ZFSet.{u}) : Prop :=
  ZFSet.IsFunc X.carrier Y.carrier f ∧
  (∀ x ∈ X.carrier, ∀ y ∈ X.carrier, app f (bin X.add x y) = bin Y.add (app f x) (app f y)) ∧
  ∀ r ∈ s, ∀ x ∈ X.carrier, app f (bin X.smul r x) = bin Y.smul r (app f x)

def homSet (s : ZFSet.{u}) (X Y : ModuleCode.{u}) := (ZFSet.funs X.carrier Y.carrier).sep (IsLinear s X Y)

theorem mem_homSet {s f : ZFSet.{u}} {X Y : ModuleCode.{u}} : f ∈ homSet s X Y ↔ IsLinear s X Y f := by
  rw [homSet,ZFSet.mem_sep,ZFSet.mem_funs]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

variable {S : Type u} [Ring S] [ScalarCarrier S]

structure Presentation (X : ModuleCode.{u}) (M : ModuleCat.{u} S) extends SetPresentation X.carrier M where
  add_isFunc : ZFSet.IsFunc X.carrier (ZFSet.funs X.carrier X.carrier) X.add
  smul_isFunc : ZFSet.IsFunc (ScalarCarrier.carrier S) (ZFSet.funs X.carrier X.carrier) X.smul
  val_zero : val 0 = X.zero
  val_add : ∀ a b : M, val (a + b) = bin X.add (val a) (val b)
  val_smul : ∀ (s : S) (a : M), val (s • a) = bin X.smul ((ScalarCarrier.presentation (S := S)).val s) (val a)

def canonical (M : ModuleCat.{u} S) : ModuleCode.{u} :=
  ⟨InverseSystem.Material.carrier M,element (0 : M),binary (· + · : M → M → M),(ScalarCarrier.presentation (S := S)).encode ((SetPresentation.canonical M).functions (SetPresentation.canonical M)) (· • · : S → M → M)⟩

def canonicalPresentation (M : ModuleCat.{u} S) : (canonical M).Presentation M where
  toSetPresentation := SetPresentation.canonical M
  add_isFunc := SetPresentation.binary_isFunc _
  smul_isFunc := (ScalarCarrier.presentation (S := S)).encode_isFunc ((SetPresentation.canonical M).functions (SetPresentation.canonical M)) _
  val_zero := rfl
  val_add _ _ := (app_binary _ _ _).symm
  val_smul r a := by
    change element (r • a) = app (app ((ScalarCarrier.presentation (S := S)).encode _ _) ((ScalarCarrier.presentation (S := S)).val r)) (element a)
    rw [SetPresentation.app_encode]
    exact (app_unary (fun x : M => r • x) a).symm

namespace Presentation
variable {X Y : ModuleCode.{u}} {M N : ModuleCat.{u} S} (P : X.Presentation M) (Q : Y.Presentation N)

def encode (f : M ⟶ N) := P.toSetPresentation.encode Q.toSetPresentation f

theorem app_encode (f : M ⟶ N) (x : M) : app (P.encode Q f) (P.val x) = Q.val (f x) :=
  P.toSetPresentation.app_encode Q.toSetPresentation f x

theorem encode_linear (f : M ⟶ N) : IsLinear (ScalarCarrier.carrier S) X Y (P.encode Q f) := by
  refine ⟨P.toSetPresentation.encode_isFunc Q.toSetPresentation f,?_,?_⟩
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx
    obtain ⟨b,rfl⟩ := (P.mem_iff _).1 hy
    rw [← P.val_add,app_encode,app_encode,app_encode,← Q.val_add,map_add]
  · intro r hr x hx
    obtain ⟨t,rfl⟩ := ((ScalarCarrier.presentation (S := S)).mem_iff _).1 hr
    obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx
    rw [← P.val_smul,app_encode,app_encode,← Q.val_smul,map_smul]

theorem encode_surjective {f : ZFSet.{u}} (hf : IsLinear (ScalarCarrier.carrier S) X Y f) :
    ∃ g : M ⟶ N, P.encode Q g = f := by
  obtain ⟨g,rfl⟩ := P.toSetPresentation.encode_surjective Q.toSetPresentation f hf.1
  refine ⟨ModuleCat.ofHom {toFun := g,map_add' := ?_,map_smul' := ?_},rfl⟩
  · intro a b
    apply Q.val.injective
    have he := hf.2.1 _ (P.val_mem a) _ (P.val_mem b)
    simpa only [← P.val_add,SetPresentation.app_encode,← Q.val_add] using he
  · intro r a
    apply Q.val.injective
    have he := hf.2.2 _ ((ScalarCarrier.presentation (S := S)).val_mem r) _ (P.val_mem a)
    simpa only [← P.val_smul,SetPresentation.app_encode,← Q.val_smul] using he

def homEquiv : (M ⟶ N) ≃ (homSet (ScalarCarrier.carrier S) X Y).toSet :=
  Equiv.ofBijective (fun f => ⟨P.encode Q f,mem_homSet.2 (P.encode_linear Q f)⟩)
    ⟨fun f g e => ModuleCat.hom_ext (LinearMap.ext (fun a => congrFun
        (P.toSetPresentation.encode_injective Q.toSetPresentation (congrArg Subtype.val e)) a)),
      fun ⟨c,hc⟩ => by
        obtain ⟨f,e⟩ := P.encode_surjective Q (mem_homSet.1 hc)
        exact ⟨f,Subtype.ext e⟩⟩

end Presentation
end ModuleCode
end
end Cotorsion.GBC
