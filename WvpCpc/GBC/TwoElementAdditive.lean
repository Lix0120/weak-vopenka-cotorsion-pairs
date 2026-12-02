import WvpCpc.GBC.RestrictCoefficients
import WvpCpc.GBC.TwoElementCoefficients

namespace Cotorsion.GBC.TwoElementRing
open InternalModule FreeModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem linear_of_add {X Y : Fields M} {g : M} (B : RightModule h (fields h) X) (C : RightModule h (fields h) Y)
    (fg : IsFunction r (X 0) (Y 0) g) (add : ∀ x, r x (X 0) → ∀ y, r y (X 0) →
      h.value g (h.bin (X 2) x y)=h.bin (Y 2) (h.value g x) (h.value g y)) : Linear h (carrier h) X Y g := by
  have zero := C.cancel_idempotent (h.value_mem fg B.zero_mem) (by rw [← add _ B.zero_mem _ B.zero_mem,B.zero_add _ B.zero_mem])
  refine ⟨fg,add,?_⟩
  intro a ma x mx
  rcases (mem_carrier h).1 ma with ⟨a,rfl⟩
  cases a with
  | false =>
    change h.value g (h.bin (X 3) (fields h 1) x)=h.bin (Y 3) (fields h 1) (h.value g x)
    rw [B.zero_smul _ mx,C.zero_smul _ (h.value_mem fg mx),zero]
  | true =>
    change h.value g (h.bin (X 3) (fields h 2) x)=h.bin (Y 3) (fields h 2) (h.value g x)
    rw [B.one_smul _ mx,C.one_smul _ (h.value_mem fg mx)]

variable (W : NaturalNumbers h)
local notation "K" => coefficients W

structure MapValues (I : M) (X : Fields M) (f : M → M) : Prop where
  internal : h.ClassMap f
  mem : ∀ x : Vector K I, r (f x.1) (X 0)
  add : ∀ x y : Vector K I, f (x+y).1=h.bin (X 2) (f x.1) (f y.1)

theorem MapValues.code {I : M} {X : Fields M} (B : RightModule h (fields h) X) {f : M → M} (F : MapValues W I X f) :
    ∃ g, Linear h (carrier h) (FreeModule.fields K I) X g ∧ ∀ x : Vector K I, h.value g x.1=f x.1 := by
  obtain ⟨_,g,fg,ev,_⟩ := F.internal.onSet h (FreeModule.coefficients K I)
  refine ⟨g,linear_of_add (FreeModule.module K I) B (h.IsFunction_of_values fg (fun x hx => (ev x hx).symm ▸ F.mem ⟨x,hx⟩)) ?_,fun x => ev _ x.2⟩
  intro x hx y hy
  let v : Vector K I := ⟨x,hx⟩
  let w : Vector K I := ⟨y,hy⟩
  exact (ev _ (v+w).2).trans ((F.add v w).trans (congrArg₂ (h.bin (X 2)) (ev x hx).symm (ev y hy).symm))

theorem MapValues.ext {I : M} {X : Fields M} (B : RightModule h (fields h) X) {f g : M → M} (F : MapValues W I X f)
    (G : MapValues W I X g) (eq : ∀ i : Point (r:=r) I, f (basisVector K i).1=g (basisVector K i).1) (v : Vector K I) : f v.1=g v.1 := by
  obtain ⟨p,fp,ep⟩ := F.code W B
  obtain ⟨q,fq,eq'⟩ := G.code W B
  exact (ep v).symm.trans ((linear_eq_of_support K B fp fq v (fun i _ => (ep _).trans ((eq i).trans (eq' _).symm))).trans (eq' v))

end
end Cotorsion.GBC.TwoElementRing
