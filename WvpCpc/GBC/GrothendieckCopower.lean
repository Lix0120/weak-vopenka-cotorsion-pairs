import WvpCpc.GBC.GrothendieckHom

namespace Cotorsion.GBC.PreadditiveCoding
open CategoryTheory InternalModule
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D : Type v} [Category.{w} D] [Preadditive D] (C : PreadditiveCoding h D)
noncomputable section

abbrev Family (U : D) (I : M) (X : D) := {a : M // IsFunction r I (C.homSet (C.object U) (C.object X)) a}

namespace Family
variable {C} {U : D} {I : M} {X Y : D}
def entry (a : C.Family U I X) (i : M) (hi : r i I) : U ⟶ X :=
  (C.hom U X).symm ⟨h.value a.1 i,h.value_mem a.2 hi⟩

theorem entry_val (a : C.Family U I X) (i : M) (hi : r i I) : C.val (entry a i hi)=h.value a.1 i :=
  congrArg Subtype.val ((C.hom U X).apply_symm_apply _)

def post (a : C.Family U I X) (f : X ⟶ Y) : C.Family U I Y := ⟨_,h.compose_function a.2 (C.post_linear U f).func⟩
theorem post_entry (a : C.Family U I X) (f : X ⟶ Y) (i : M) (hi : r i I) :
    entry (post a f) i hi=entry a i hi ≫ f := by
  apply C.val_injective
  exact (entry_val _ i hi).trans ((h.compose_value a.2 hi).trans
    ((congrArg (h.value (C.post (C.object U) (C.object X) (C.object Y) (C.val f))) (entry_val a i hi).symm).trans (C.post_value _ _)))

theorem ext {a b : C.Family U I X} (eq : ∀ i hi, entry a i hi=entry b i hi) : a=b :=
  Subtype.ext (h.function_ext a.2 b.2 fun i hi=>(entry_val a i hi).symm.trans ((congrArg C.val (eq i hi)).trans (entry_val b i hi)))

/-- A class function on the index set gives an internal family. -/
def ofClass {f : M → M} (cf : h.ClassMap f) (valid : ∀ i, r i I → r (f i) (C.homSet (C.object U) (C.object X))) : C.Family U I X :=
  ⟨h.table (f ∘ h.second) (h.classMap_second.comp h cf) h.emptySet I,
    let d := h.table_function (h.classMap_second.comp h cf) h.emptySet I
    h.IsFunction_of_values d.choose_spec.1 fun i hi=>by simpa only [h.table_val _ _ _ _ hi,Function.comp_apply,h.second_pair] using valid i hi⟩

theorem ofClass_value {f : M → M} (cf : h.ClassMap f) (valid : ∀ i, r i I → r (f i) (C.homSet (C.object U) (C.object X)))
    (i : M) (hi : r i I) : C.val (entry (ofClass cf valid) i hi)=f i :=
  (entry_val _ _ hi).trans (by simpa only [Function.comp_apply,h.second_pair] using h.table_val (h.classMap_second.comp h cf) h.emptySet I i hi)
end Family

/-- The coproduct of I copies of U, with its universal property for internal families. -/
structure Copower (U : D) (I : M) where
  obj : D
  inclusions : C.Family U I obj
  desc_exists : ∀ (X : D) (a : C.Family U I X), ∃! f : obj ⟶ X, Family.post inclusions f=a

namespace Copower
variable {C} {U : D} {I : M} (P : C.Copower U I)
abbrev ι (i : M) (hi : r i I) := Family.entry P.inclusions i hi

def desc {X : D} (a : C.Family U I X) := (P.desc_exists X a).choose
theorem desc_comp {X : D} (a : C.Family U I X) (i : M) (hi : r i I) : P.ι i hi ≫ P.desc a=Family.entry a i hi :=
  (Family.post_entry P.inclusions (P.desc a) i hi).symm.trans (congrArg (fun z=>Family.entry z i hi) (P.desc_exists X a).choose_spec.1)

theorem hom_ext {X : D} {f g : P.obj ⟶ X} (eq : ∀ i hi, P.ι i hi ≫ f=P.ι i hi ≫ g) : f=g :=
  (P.desc_exists X (Family.post P.inclusions g)).unique (Family.ext fun i hi=>
    (Family.post_entry _ _ i hi).trans ((eq i hi).trans (Family.post_entry _ _ i hi).symm)) rfl

end Copower
end
end Cotorsion.GBC.PreadditiveCoding
