import WvpCpc.GBC.GrothendieckCoding

namespace Cotorsion.GBC
open CategoryTheory InternalModule
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace InternalModule.Complex.ScalarPresentation
variable {S : Type v} [Ring S] {R : RingFields M} (P : ScalarPresentation h R S)

include P in
theorem ringAxioms (add : IsFunction r (R 0) (h.functions (R 0) (R 0)) (R 3))
    (mul : IsFunction r (R 0) (h.functions (R 0) (R 0)) (R 4)) : RingAxioms h R := by
  have m (x : S) := (P.members _).2 ⟨x,rfl⟩
  have gen {Q : M → Prop} (v : ∀ x, Q (P.val x)) (x : M) (mx : r x (R 0)) : Q x :=
    ((P.members x).1 mx).elim fun a e=>e ▸ v a
  refine ⟨⟨P.zero ▸ m 0,add,?_,?_,?_,?_⟩,P.one ▸ m 1,mul,?_,?_,?_,?_,?_⟩
  · exact gen (fun x=>gen (fun y=>gen (fun z=>by simp only [P.add,add_assoc])))
  · exact gen (fun x=>by simp only [P.zero,P.add,zero_add])
  · exact gen (fun x=>⟨P.val (-x),m _,by simp only [P.add,neg_add_cancel,P.zero]⟩)
  · exact gen (fun x=>gen (fun y=>by simp only [P.add,add_comm]))
  · exact gen (fun x=>gen (fun y=>gen (fun z=>by simp only [P.mul,mul_assoc])))
  · exact gen (fun x=>by simp only [P.one,P.mul,one_mul])
  · exact gen (fun x=>by simp only [P.one,P.mul,mul_one])
  · exact gen (fun x=>gen (fun y=>gen (fun z=>by simp only [P.add,P.mul,mul_add])))
  · exact gen (fun x=>gen (fun y=>gen (fun z=>by simp only [P.add,P.mul,add_mul])))
end InternalModule.Complex.ScalarPresentation

namespace PreadditiveCoding
open CoherentEnd
variable {D : Type v} [Category.{w} D] [Preadditive D] (C : PreadditiveCoding h D)
private theorem add_function (X Y : D) : IsFunction r (C.homSet (C.object X) (C.object Y))
    (h.functions (C.homSet (C.object X) (C.object Y)) (C.homSet (C.object X) (C.object Y))) (C.addTable (C.object X) (C.object Y)) := by
  apply (C.homPresentation X Y).operation_function
  intro _ mf _ mg
  obtain ⟨f,rfl⟩ := C.mem_hom.1 mf
  obtain ⟨g,rfl⟩ := C.mem_hom.1 mg
  exact ⟨f+g,C.add_value _ _⟩

theorem endRing_axioms (U : D) : RingAxioms h (C.endRing U) := by
  apply (C.scalar U).ringAxioms (C.add_function U U)
  apply (C.homPresentation U U).operation_function
  intro _ mf _ mg
  obtain ⟨f,rfl⟩ := C.mem_hom.1 mf
  obtain ⟨g,rfl⟩ := C.mem_hom.1 mg
  exact ⟨g ≫ f,C.mul_value f g⟩

theorem homModule_axioms (U X : D) : RightModule h (C.endRing U) (C.homModule (C.object U) (C.object X)) := by
  apply (C.homPresentation U X).module (C.add_function U X)
  apply (C.homPresentation U X).operation_function
  intro _ ms _ mf
  obtain ⟨s,rfl⟩ := C.mem_hom.1 ms
  obtain ⟨f,rfl⟩ := C.mem_hom.1 mf
  exact ⟨s ≫ f,C.comp_value s f⟩

private theorem post_class (u x y g : M) : h.ClassMap (fun p=>C.comp u x y (h.second p) g) :=
  C.comp_class (h.classMap_const _) (h.classMap_const _) (h.classMap_const _) h.classMap_second (h.classMap_const _)

def post (u x y g : M) := h.table (fun p=>C.comp u x y (h.second p) g) (C.post_class u x y g) h.emptySet (C.homSet u x)

theorem post_value {U X Y : D} (f : U ⟶ X) (g : X ⟶ Y) :
    h.value (C.post (C.object U) (C.object X) (C.object Y) (C.val g)) (C.val f)=C.val (f ≫ g) :=
  (h.table_val _ _ _ _ (C.hom U X f).2).trans (by rw [h.second_pair]; exact C.comp_eq f g)

theorem post_linear (U : D) {X Y : D} (g : X ⟶ Y) :
    Linear h (C.endRing U 0) (C.homModule (C.object U) (C.object X)) (C.homModule (C.object U) (C.object Y))
      (C.post (C.object U) (C.object X) (C.object Y) (C.val g)) := by
  obtain ⟨_,F,_⟩ := h.table_function (C.post_class (C.object U) (C.object X) (C.object Y) (C.val g)) h.emptySet (C.homSet (C.object U) (C.object X))
  exact (C.homPresentation U X).material_linear (C.homPresentation U Y) ((preadditiveCoyonedaObj U).map g).hom F (fun f=>C.post_value f g)

def coyoneda (U : D) : D ⥤ MaterialModuleCat h (C.endRing U) where
  obj X := ⟨_,C.homModule_axioms U X⟩
  map {X Y} g := ⟨_,mem_homs.2 (C.post_linear U g)⟩
  map_id X := by
    apply MaterialModuleCat.hom_ext
    intro _ mf
    obtain ⟨f,rfl⟩ := C.mem_hom.1 mf
    exact (C.post_value f (𝟙 X)).trans ((congrArg C.val (Category.comp_id f)).trans (h.identity_value (C.hom U X f).2).symm)
  map_comp {X Y Z} g k := by
    apply MaterialModuleCat.hom_ext
    intro _ mf
    obtain ⟨f,rfl⟩ := C.mem_hom.1 mf
    exact (C.post_value f (g ≫ k)).trans ((congrArg C.val (Category.assoc f g k).symm).trans
      ((C.post_value (f ≫ g) k).symm.trans (((congrArg (h.value (C.post (C.object U) (C.object Y) (C.object Z) (C.val k))) (C.post_value f g)).symm).trans
      (h.compose_value (C.post_linear U g).func (C.hom U X f).2).symm)))

theorem map_value {U X Y : D} (f : U ⟶ X) (g : X ⟶ Y) : h.value ((C.coyoneda U).map g).1 (C.val f)=C.val (f ≫ g) := C.post_value f g

theorem faithful_of_separator (U : D) (sep : IsSeparator U) : (C.coyoneda U).Faithful := by
  constructor
  intro X Y a b eq
  apply sep a b
  intro W m f
  have e : W=U := m
  subst W
  apply C.val_injective
  exact (C.map_value f a).symm.trans ((congrArg (fun k : (C.coyoneda U).obj X ⟶ (C.coyoneda U).obj Y=>h.value k.1 (C.val f)) eq).trans (C.map_value f b))

end PreadditiveCoding
end
end Cotorsion.GBC
