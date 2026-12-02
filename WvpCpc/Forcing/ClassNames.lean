import WvpCpc.Forcing.RestrictionPair

namespace Cotorsion.Forcing.BooleanAction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
universe u v w
noncomputable section
variable {B : Type w} [BooleanAlgebra B] {C : Type u} [Category.{v} C] [Abelian C]
variable (F : BooleanAction B C)

theorem localIso_mono {b c : B} {X Y : C} (h : F.LocalIso b X Y) (hc : c ≤ b) :
    F.LocalIso c X Y := by
  obtain ⟨f,g,hf,hg⟩ := h
  let e : X ⟶ X := (F.part c).app X
  let v : Y ⟶ Y := (F.part c).app Y
  have eb : e ≫ (F.part b).app X = e := (F.inf c b X).symm.trans (by rw [inf_eq_left.mpr hc])
  have vb : v ≫ (F.part b).app Y = v := (F.inf c b Y).symm.trans (by rw [inf_eq_left.mpr hc])
  have ee : e ≫ e = e := (F.inf c c X).symm.trans (by rw [inf_idem])
  have vv : v ≫ v = v := (F.inf c c Y).symm.trans (by rw [inf_idem])
  refine ⟨e ≫ f,v ≫ g,?_,?_⟩
  · rw [assoc,← assoc f v,show f ≫ v = e ≫ f from (F.part c).naturality f,assoc,← assoc e e,ee,hf,eb]
  · rw [assoc,← assoc g e,show g ≫ e = v ≫ g from (F.part c).naturality g,assoc,← assoc v v,vv,hg,vb]

/-- The two orthogonality equalities for arbitrary Boolean-valued class predicates. -/
structure Orthogonals (A D : C → B) : Prop where
  left : ∀ b X, b ≤ A X ↔ ∀ c ≤ b, ∀ Y, c ≤ D Y → F.LocalExt c X Y
  right : ∀ b Y, b ≤ D Y ↔ ∀ c ≤ b, ∀ X, c ≤ A X → F.LocalExt c X Y

variable {F} {A D : C → B}

def Orthogonals.leftName (h : F.Orthogonals A D) : F.ClassName where
  mem := A
  invariant := by
    intro b X Y hi
    apply (h.left _ Y).2
    intro d hd Z hz
    have hh := hd.trans inf_le_left
    let e := ((F.localIso_iff d X Y).1 (F.localIso_mono hi hh)).some
    intro E i q w he
    exact ExtOrth.of_iso ((h.left (A X) X).1 le_rfl d (hd.trans inf_le_right) Z hz) e (Iso.refl _) i q w he

def Orthogonals.rightName (h : F.Orthogonals A D) : F.ClassName where
  mem := D
  invariant := by
    intro b X Y hi
    apply (h.right _ Y).2
    intro d hd Z hz
    let e := ((F.localIso_iff d X Y).1 (F.localIso_mono hi (hd.trans inf_le_left))).some
    intro E i q w he
    exact ExtOrth.of_iso ((h.right (D X) X).1 le_rfl d (hd.trans inf_le_right) Z hz) (Iso.refl _) e i q w he

theorem Orthogonals.external (h : F.Orthogonals A D) :
    IsCotorsionPair (fun X => A X = ⊤) (fun Y => D Y = ⊤) :=
  F.local_external_pair h.leftName h.rightName ⟨h.left,h.right⟩

end
end Cotorsion.Forcing.BooleanAction
