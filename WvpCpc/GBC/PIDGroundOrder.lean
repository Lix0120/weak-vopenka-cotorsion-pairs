import WvpCpc.GBC.PIDGenericPower

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A global order refining the rank order, with minima for all nonempty admissible classes. -/
structure GlobalOrder (h : Model r classes) where
  lt : M → M → Prop
  definable : ∀ {x y : M → M}, h.ClassMap x → h.ClassMap y → {i | lt (x i) (y i)} ∈ classes
  total : ∀ x y, lt x y ∨ x=y ∨ lt y x
  child : ∀ x s a, r (h.opair x s) a → lt x a
  minimum : ∀ {F : M → Prop}, {x | F x} ∈ classes → (∃ x, F x) → ∃ a, F a ∧ ∀ x, F x → ¬lt x a

private theorem minimum_value {F : M → Prop} (cF : {x | F x} ∈ classes) {v : M → M} (cv : h.ClassMap v)
    (ex : ∃ x, F x) : ∃ i, (∃ x, F x ∧ v x=i) ∧ ∀ x, F x → ¬r (v x) i := by
  let B := {i | ∃ x, F x ∧ v x=i}
  have cB : B ∈ classes := h.exists_class (h.class_conj (h.classMap_second.preimage h cF)
    ((h.classMap_second.comp h cv).equalizer h h.classMap_first))
  obtain ⟨x,mx⟩ := ex
  obtain ⟨i,yes,least⟩ := h.class_foundation cB ⟨_,⟨x,mx,rfl⟩⟩
  exact ⟨i,yes,fun x fx lt => least _ lt ⟨x,fx,rfl⟩⟩

theorem globalOrder_exists (h : Model r classes) : Nonempty (GlobalOrder h) := by
  obtain ⟨V⟩ := rankData_exists h
  let L (a : M) := V.level (h.successor a)
  let cL := h.classMap_successor.comp h V.level_class
  let C := {v | OrdinalIn r (h.first (h.second v)) ∧
    Surjection h (h.first (h.second v)) (L (h.first v)) (h.second (h.second v))}
  let left := h.classMap_second.comp h h.classMap_first
  let right := h.classMap_second.comp h h.classMap_second
  have cC : C ∈ classes := h.class_conj (left.preimage h h.ordinalClass_mem)
    (ModelOps.surjection_class h left (h.classMap_first.comp h cL) right)
  obtain ⟨F,cF,spec⟩ := h.choiceMap cC
  have ur (a y : M) : Rel r C a y ↔ OrdinalIn r (h.first y) ∧ Surjection h (h.first y) (L a) (h.second y) := by simp [C,h.rel_iff]
  have enum (a : M) : OrdinalIn r (h.first (F a)) ∧ Surjection h (h.first (F a)) (L a) (h.second (F a)) := by
    obtain ⟨o,f,of',onto⟩ := ModelOps.enumeration_exists h (L a)
    exact (ur a _).1 (spec a ⟨h.opair o f,(ur a _).2 (by simpa only [h.first_pair,h.second_pair] using And.intro of' onto)⟩)
  let dom (x : M) := h.first (F (V.rank x))
  let read (x i : M) := h.value (h.second (F (V.rank x))) i
  let base := V.rank_class.comp h cF
  let cd := base.comp h h.classMap_first
  let cm := base.comp h h.classMap_second
  let B := {z | let x := h.first z; let i := h.second z
    r i (dom x) ∧ read x i=x ∧ ∀ j, r j i → read x j≠x}
  have cB : B ∈ classes := by
    let x := h.classMap_first
    let jx := h.classMap_first.comp h h.classMap_first
    exact h.class_conj (h.classMap_second.membership h (x.comp h cd)) (h.class_conj
      (((x.comp h cm).apply h h.classMap_second).equalizer h x)
      (h.all_mem_class h.classMap_second (h.class_neg (((jx.comp h cm).apply h h.classMap_second).equalizer h jx))))
  obtain ⟨idx,ci,ei⟩ := h.choiceMap cB
  have ri (x i : M) : Rel r B x i ↔ r i (dom x) ∧ read x i=x ∧ ∀ j, r j i → read x j≠x := by simp [h.rel_iff,B]
  have index (x : M) : r (idx x) (dom x) ∧ read x (idx x)=x := by
    have Lx : r x (L (V.rank x)) := (V.mem_level (h.successor_ordinal (V.ordinal x))).2 ((h.mem_successor _ _).2 (Or.inl rfl))
    obtain ⟨j,mj,eq⟩ := (enum (V.rank x)).2.onto x Lx
    let A := {j | r j (dom x) ∧ read x j=x}
    have cA : A ∈ classes := h.class_conj (h.classMap_id.membership h (h.classMap_const _))
      (((h.classMap_const _).apply h h.classMap_id).equalizer h (h.classMap_const _))
    obtain ⟨j,⟨jD,jx⟩,min⟩ := h.class_foundation cA ⟨j,mj,eq⟩
    have picked := (ri x _).1 (ei x ⟨j,(ri x j).2 ⟨jD,jx,fun k kj e => min k kj ⟨(enum _).1.1 _ jD _ kj,e⟩⟩⟩)
    exact ⟨picked.1,picked.2.1⟩
  let lt (x y : M) := r (V.rank x) (V.rank y) ∨ (V.rank x=V.rank y ∧ r (idx x) (idx y))
  refine ⟨⟨lt,?_,?_,?_,?_⟩⟩
  · intro x y cx cy
    let a := cx.comp h V.rank_class
    let b := cy.comp h V.rank_class
    have c := h.implication_class (h.class_neg (a.membership h b)) (h.class_conj (a.equalizer h b) ((cx.comp h ci).membership h (cy.comp h ci)))
    convert c using 1
    ext z
    change (_ ∨ (_ ∧ _)) ↔ (¬_ → _ ∧ _)
    tauto
  · intro x y
    rcases h.ordinal_trichotomy (V.ordinal x) (V.ordinal y) with a|e|b
    · exact Or.inl (Or.inl a)
    · rcases h.ordinal_trichotomy (Model.ordinal_mem (enum _).1 (index x).1) (Model.ordinal_mem (enum _).1 (index y).1) with a|same|b
      · exact Or.inl (Or.inr ⟨e,a⟩)
      · exact Or.inr (Or.inl ((index x).2.symm.trans ((by simp only [read,e,same] : read x (idx x)=read y (idx y)).trans (index y).2)))
      · exact Or.inr (Or.inr (Or.inr ⟨e.symm,b⟩))
    · exact Or.inr (Or.inr (Or.inl b))
  · intro x s a ent
    have one : r (V.rank x) (V.rank (h.upair x x)) := V.rank_mem (h.mem_upair.2 (Or.inl rfl))
    have two : r (V.rank (h.upair x x)) (V.rank (h.opair x s)) := V.rank_mem (h.mem_upair.2 (Or.inl rfl))
    exact Or.inl ((V.ordinal a).1 _ (V.rank_mem ent) _ ((V.ordinal _).1 _ two _ one))
  · intro A cA ex
    obtain ⟨k,⟨x,mx,ex⟩,kr⟩ := minimum_value cA V.rank_class ex
    have fit := h.class_conj cA (V.rank_class.equalizer h (h.classMap_const k))
    obtain ⟨j,⟨a,⟨ma,ea⟩,ja⟩,jr⟩ := minimum_value (F:=fun x => A x ∧ V.rank x=k) fit ci ⟨x,mx,ex⟩
    refine ⟨a,ma,fun y my before => ?_⟩
    rcases before with b|⟨rnk,i⟩
    · exact kr y my (ea ▸ b)
    · exact jr y ⟨my,rnk.trans ea⟩ (ja ▸ i)

end
end Cotorsion.GBC.Wilson
