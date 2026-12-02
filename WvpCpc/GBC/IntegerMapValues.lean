import WvpCpc.GBC.FreeModuleFunctor
import WvpCpc.GBC.IntegerLinearity

namespace Cotorsion.GBC.InternalInteger
open InternalModule FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
local notation "K" => Coefficients.integer N
noncomputable section

structure AdditiveValues (X Y : Fields M) (f : M → M) : Prop where
  internal : h.ClassMap f
  mem : ∀ x, r x (X 0) → r (f x) (Y 0)
  add : ∀ x, r x (X 0) → ∀ y, r y (X 0) → f (h.bin (X 2) x y) = h.bin (Y 2) (f x) (f y)

theorem AdditiveValues.code {X Y : Fields M} {f : M → M} (A : RightModule h (fields N) X)
    (B : RightModule h (fields N) Y) (F : AdditiveValues (h:=h) X Y f) :
    ∃ g, Linear h (carrier N) X Y g ∧ ∀ x, r x (X 0) → h.value g x=f x := by
  obtain ⟨_,g,fg,ev,_⟩ := F.internal.onSet h (X 0)
  refine ⟨g,(linear_iff_additive N A B).2 ⟨h.IsFunction_of_values fg
    (fun x hx => (ev x hx).symm ▸ F.mem x hx),?_⟩,ev⟩
  intro x hx y hy
  exact (ev _ (h.bin_mem A.add_func hx hy)).trans ((F.add x hx y hy).trans
    (congrArg₂ (h.bin (Y 2)) (ev x hx).symm (ev y hy).symm))

theorem AdditiveValues.of_linear {X Y : Fields M} {s f : M} (F : Linear h s X Y f) :
    AdditiveValues (h:=h) X Y (h.value f) :=
  ⟨(h.classMap_const _).apply h h.classMap_id,fun _ m => h.value_mem F.func m,F.map_add⟩

theorem AdditiveValues.sum {X Y : Fields M} {f g : M → M} (B : RightModule h (fields N) Y)
    (F : AdditiveValues (h:=h) X Y f) (G : AdditiveValues (h:=h) X Y g) :
    AdditiveValues (h:=h) X Y (fun x => h.bin (Y 2) (f x) (g x)) := by
  refine ⟨((h.classMap_const _).apply h F.internal).apply h G.internal,
    fun x mx => h.bin_mem B.add_func (F.mem _ mx) (G.mem _ mx),?_⟩
  intro x mx y my
  rw [F.add x mx y my,G.add x mx y my]
  let a : B.toAdditive.Element := ⟨f x,F.mem x mx⟩
  let b : B.toAdditive.Element := ⟨f y,F.mem y my⟩
  let c : B.toAdditive.Element := ⟨g x,G.mem x mx⟩
  let d : B.toAdditive.Element := ⟨g y,G.mem y my⟩
  exact congrArg (fun z : B.toAdditive.Element => z.1) (add_add_add_comm a b c d)

theorem AdditiveValues.ext_basis {I : M} {Y : Fields M} (B : RightModule h (fields N) Y) {f g : M → M}
    (F : AdditiveValues (h:=h) (FreeModule.fields K I) Y f) (G : AdditiveValues (h:=h) (FreeModule.fields K I) Y g)
    (eq : ∀ i, r i I → f (basis K I i)=g (basis K I i)) {v : M} (mv : r v (coefficients K I)) : f v=g v := by
  obtain ⟨p,fp,ep⟩ := F.code N (FreeModule.module K I) B
  obtain ⟨q,fq,eq'⟩ := G.code N (FreeModule.module K I) B
  refine (ep _ mv).symm.trans ((linear_eq_of_support K B fp fq ⟨v,mv⟩ ?_).trans (eq' _ mv))
  intro i _
  exact (ep _ (basisVector K i).2).trans ((eq i.1 i.2).trans (eq' _ (basisVector K i).2).symm)

end
end Cotorsion.GBC.InternalInteger
