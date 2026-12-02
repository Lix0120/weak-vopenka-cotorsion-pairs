import WvpCpc.GBC.QuotientModules

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
open scoped Classical

namespace Model
def one := h.successor h.emptySet
def two := h.upair h.emptySet h.one

private def selectTwo (x y p : M) := if h.second p = h.emptySet then x else y
private theorem classMap_selectTwo (x y : M) : h.ClassMap (h.selectTwo x y) :=
  ClassMap.ite h (h.classMap_second.equalizer h (h.classMap_const h.emptySet)) (h.classMap_const _) (h.classMap_const _)

def pairFunction (x y : M) := h.table (h.selectTwo x y) (h.classMap_selectTwo x y) h.emptySet h.two
theorem zero_in_two : r h.emptySet h.two := h.mem_upair.2 (Or.inl rfl)
theorem one_in_two : r h.one h.two := h.mem_upair.2 (Or.inr rfl)
@[simp] theorem pairFunction_zero (x y : M) : h.value (h.pairFunction x y) h.emptySet = x := by
  simp [pairFunction,h.table_val _ _ _ _ h.zero_in_two,selectTwo]
@[simp] theorem pairFunction_one (x y : M) : h.value (h.pairFunction x y) h.one = y := by
  rw [pairFunction,h.table_val _ _ _ _ h.one_in_two]
  simp [selectTwo,one,h.successor_ne_empty]

theorem pairFunction_func {x y V : M} (hx : r x V) (hy : r y V) : IsFunction r h.two V (h.pairFunction x y) := by
  obtain ⟨_,hf,_⟩ := h.table_function (h.classMap_selectTwo x y) h.emptySet h.two
  refine h.IsFunction_of_values hf (fun i hi => ?_)
  rcases h.mem_upair.1 hi with e | e
  · subst i
    rwa [h.pairFunction_zero]
  · subst i
    rwa [h.pairFunction_one]
end Model

namespace InternalModule
variable {h} {R : RingFields M} {X Y : Fields M}

structure Product (R : RingFields M) (X Y : Fields M) where
  obj : Fields M
  module : RightModule h R obj
  fst : M
  snd : M
  fst_linear : Linear h (R 0) obj X fst
  snd_linear : Linear h (R 0) obj Y snd
  point : ∀ x, r x (X 0) → ∀ y, r y (Y 0) → ∃! t, r t (obj 0) ∧ h.value fst t = x ∧ h.value snd t = y
  lift : ∀ A : Fields M, RightModule h R A → ∀ f g, Linear h (R 0) A X f → Linear h (R 0) A Y g →
    ∃! t, Linear h (R 0) A obj t ∧ ∀ a, r a (A 0) → h.value fst (h.value t a) = h.value f a ∧ h.value snd (h.value t a) = h.value g a

/-- The binary product of internal right modules, including the product of their underlying sets. -/
theorem product_exists (ring : RingAxioms h R) (hX : RightModule h R X) (hY : RightModule h R Y) : Nonempty (Product (h:=h) R X Y) := by
  let D : Diagram M := ⟨h.two,h.pairFunction (X 0) (Y 0),h.pairFunction (X 1) (Y 1),
    h.pairFunction (X 2) (Y 2),h.pairFunction (X 3) (Y 3),h.emptySet,h.emptySet⟩
  have sx : D.stage h h.emptySet = X := by funext i; fin_cases i <;> simp [D,Diagram.stage]
  have sy : D.stage h h.one = Y := by funext i; fin_cases i <;> simp [D,Diagram.stage]
  have d : D.WellFormed h R := by
    refine ⟨fun i hi => ?_,fun i _ j _ e => (h.not_mem_empty _ e).elim⟩
    rcases (h.mem_upair.1 hi : i = h.emptySet ∨ i = h.one) with e | e
    · exact e ▸ sx ▸ hX
    · exact e ▸ sy ▸ hY
  obtain ⟨o⟩ := Diagram.operations_nonempty d
  obtain ⟨π,hπ,eπ⟩ := o.projectionCone
  let f := h.value π h.emptySet
  let g := h.value π h.one
  have fx : Linear h (R 0) o.fields X f := sx ▸ hπ.1 _ h.zero_in_two
  have gy : Linear h (R 0) o.fields Y g := sy ▸ hπ.1 _ h.one_in_two
  refine ⟨⟨o.fields,o.rightModule d ring,f,g,fx,gy,fun x hx y hy => ?_,fun A hA j p hj hp => ?_⟩⟩
  · let s := h.pairFunction x y
    have mem (i : M) (hi : r i h.two) : r (h.value s i) (h.value D.U i) := by
      rcases h.mem_upair.1 hi with eq | eq
      · simpa [s,eq,D] using hx
      · simpa [s,eq,D] using hy
    have hs : r s (D.limitCarrier h) := h.mem_sections.2 ⟨h.pairFunction_func
      (h.mem_familyUnion (show r x (h.value D.U h.emptySet) by simpa [D] using hx))
      (h.mem_familyUnion (show r y (h.value D.U h.one) by simpa [D] using hy)),mem,fun _ _ _ _ e => (h.not_mem_empty _ e).elim⟩
    refine ⟨s,⟨hs,(eπ _ h.zero_in_two _ hs).trans (h.pairFunction_zero _ _),(eπ _ h.one_in_two _ hs).trans (h.pairFunction_one _ _)⟩,
      fun t ht => h.section_ext ht.1 hs (fun i hi => ?_)⟩
    rcases (h.mem_upair.1 hi : i = h.emptySet ∨ i = h.one) with e | e
    · exact e ▸ (eπ _ h.zero_in_two _ ht.1).symm.trans (ht.2.1.trans (h.pairFunction_zero x y).symm)
    · exact e ▸ (eπ _ h.one_in_two _ ht.1).symm.trans (ht.2.2.trans (h.pairFunction_one x y).symm)
  · let F := h.pairFunction j p
    have cone : D.IsCone h R A F := by
      refine ⟨fun i hi => ?_,fun _ _ _ _ e => (h.not_mem_empty _ e).elim⟩
      rcases (h.mem_upair.1 hi : i = h.emptySet ∨ i = h.one) with e | e
      · simpa [F,e,sx] using hj
      · simpa [F,e,sy] using hp
    obtain ⟨t,⟨ht,et⟩,uniq⟩ := o.existsUnique_linearLift hA cone
    refine ⟨t,⟨ht,fun a ha => ⟨?_,?_⟩⟩,fun k hk => uniq k ⟨hk.1,fun a ha i hi => ?_⟩⟩
    · exact (eπ _ h.zero_in_two _ (h.value_mem ht.func ha)).trans (by simpa [F] using et a ha _ h.zero_in_two)
    · exact (eπ _ h.one_in_two _ (h.value_mem ht.func ha)).trans (by simpa [F] using et a ha _ h.one_in_two)
    · rcases (h.mem_upair.1 hi : i = h.emptySet ∨ i = h.one) with e | e
      · subst i
        simpa [F] using (eπ _ h.zero_in_two _ (h.value_mem hk.1.func ha)).symm.trans (hk.2 _ ha).1
      · subst i
        simpa [F] using (eπ _ h.one_in_two _ (h.value_mem hk.1.func ha)).symm.trans (hk.2 _ ha).2

end InternalModule
end
end Cotorsion.GBC
