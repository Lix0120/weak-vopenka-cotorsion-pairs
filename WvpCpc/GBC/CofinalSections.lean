import WvpCpc.GBC.SubadditiveColorings

namespace Cotorsion.GBC.Model
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

include h in
theorem implication_class {P Q : M → Prop} (cp : {x | P x} ∈ classes) (cq : {x | Q x} ∈ classes) :
    {x | P x → Q x} ∈ classes := by
  classical
  convert h.class_neg (h.class_conj cp (h.class_neg cq)) using 1
  ext x
  change (P x → Q x) ↔ ¬(P x ∧ ¬Q x)
  tauto

theorem exists_class {P : M → M → Prop} (c : {p | P (h.first p) (h.second p)} ∈ classes) :
    {x | ∃ y, P x y} ∈ classes := by
  classical
  simpa only [Set.compl_setOf,Set.mem_setOf_eq,h.first_pair,h.second_pair,not_forall,not_not] using
    h.class_neg (h.all_pairs_class (h.class_neg c))

theorem all_mem_class {A : M → M} {P : M → M → Prop} (cA : h.ClassMap A)
    (cp : {p | P (h.first p) (h.second p)} ∈ classes) : {x | ∀ y, r y (A x) → P x y} ∈ classes := by
  have c := h.implication_class (h.classMap_second.membership h (h.classMap_first.comp h cA)) cp
  simpa only [Set.mem_setOf_eq,h.first_pair,h.second_pair,Function.comp_apply] using h.all_pairs_class c

end Cotorsion.GBC.Model

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

/-- A set-indexed family of inverse systems on D, ordered by inclusion. -/
structure InverseSystems (h : Model r classes) (D B : M) where
  obj : M → M → M
  obj_class : ∀ {b i : M → M}, h.ClassMap b → h.ClassMap i → h.ClassMap (fun p => obj (b p) (i p))
  res : M → M → M → M → M
  res_class : ∀ {b i j x : M → M}, h.ClassMap b → h.ClassMap i → h.ClassMap j → h.ClassMap x →
    h.ClassMap (fun p => res (b p) (i p) (j p) (x p))
  mem : ∀ b, r b B → ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → ∀ x, r x (obj b j) → r (res b i j x) (obj b i)
  self : ∀ b, r b B → ∀ i, r i D → ∀ x, r x (obj b i) → res b i i x = x
  comp : ∀ b, r b B → ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k →
    ∀ x, r x (obj b k) → res b i j (res b j k x) = res b i k x

namespace InverseSystems
variable {D B : M} (T : InverseSystems h D B)

/-- A set function on D with compatible values. -/
structure Section (b s : M) : Prop where
  func : IsFunction r D (h.range s) s
  mem : ∀ i, r i D → r (h.value s i) (T.obj b i)
  restrict : ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → T.res b i j (h.value s j) = h.value s i

theorem section_class {b s : M → M} (cb : h.ClassMap b) (cs : h.ClassMap s) :
    {p | T.Section (b p) (s p)} ∈ classes := by
  have func := cs.membership h (ModelOps.classMap_functions h (h.classMap_const D) (cs.comp h h.classMap_range))
  have mem : {p | ∀ i, r i D → r (h.value (s p) i) (T.obj (b p) i)} ∈ classes :=
    h.all_mem_class (h.classMap_const D) (((h.classMap_first.comp h cs).apply h h.classMap_second).membership h
      (T.obj_class (h.classMap_first.comp h cb) h.classMap_second))
  have res : {p | ∀ i, r i D → ∀ j, r j D → SubsetOf r i j →
      T.res (b p) i j (h.value (s p) j) = h.value (s p) i} ∈ classes := by
    apply h.all_mem_class (h.classMap_const D)
    apply h.all_mem_class (h.classMap_const D)
    let cp := h.classMap_first.comp h h.classMap_first
    let ci := h.classMap_first.comp h h.classMap_second
    let cj := h.classMap_second
    exact h.implication_class (h.subset_class ci cj) ((T.res_class (cp.comp h cb) ci cj ((cp.comp h cs).apply h cj)).equalizer h ((cp.comp h cs).apply h ci))
  convert h.class_conj func (h.class_conj mem res) using 1
  ext p
  change T.Section (b p) (s p) ↔ r (s p) (h.functions D (h.range (s p))) ∧ _ ∧ _
  rw [h.mem_functions]
  exact ⟨fun q => ⟨q.func,q.mem,q.restrict⟩,fun ⟨f,m,v⟩ => ⟨f,m,v⟩⟩

/-- A compatible family on a cofinal set gives a coded section on all of D. -/
theorem extend {H b : M} (hb : r b B) (dir : Directed (r := r) D) (cof : Cofinal (r := r) D H)
    {y : M → M} (cy : h.ClassMap y) (mem : ∀ i, r i H → r (y i) (T.obj b i))
    (compat : ∀ i, r i H → ∀ j, r j H → SubsetOf r i j → T.res b i j (y j) = y i) :
    ∃ s, T.Section b s ∧ ∀ i, r i D → ∀ j, r j H → SubsetOf r i j → h.value s i = T.res b i j (y j) := by
  let C := {p | r (h.second p) H ∧ SubsetOf r (h.first p) (h.second p)}
  have cC : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const H))
    (h.subset_class h.classMap_first h.classMap_second)
  obtain ⟨u,cu,pick⟩ := h.choiceMap cC
  have rel (i j : M) : Rel r C i j ↔ r j H ∧ SubsetOf r i j := by simp [C,h.rel_iff]
  have above (i : M) (hi : r i D) : r (u i) H ∧ SubsetOf r i (u i) := by
    obtain ⟨j,m⟩ := cof.2 i hi
    exact (rel i _).1 (pick i ⟨j,(rel i j).2 m⟩)
  obtain ⟨_,s,fs,ev,_⟩ := (T.res_class (h.classMap_const b) h.classMap_id cu (cu.comp h cy)).onSet h D
  have atStage (i : M) (hi : r i D) (j : M) (hj : r j H) (ij : SubsetOf r i j) :
      h.value s i = T.res b i j (y j) := by
    obtain ⟨hu,iu⟩ := above i hi
    obtain ⟨k,hk,uk,jk⟩ := dir _ (cof.1 _ hu) j (cof.1 _ hj)
    obtain ⟨l,hl,kl⟩ := cof.2 k hk
    have ul : SubsetOf r (u i) l := fun x m => kl x (uk x m)
    have jl : SubsetOf r j l := fun x m => kl x (jk x m)
    rw [ev i hi]
    change T.res b i (u i) (y (u i)) = _
    rw [← compat _ hu l hl ul,← compat j hj l hl jl,T.comp b hb i hi _ (cof.1 _ hu) l (cof.1 _ hl) iu ul _ (mem l hl),
      T.comp b hb i hi j (cof.1 j hj) l (cof.1 l hl) ij jl _ (mem l hl)]
  refine ⟨s,⟨h.IsFunction_of_values fs (fun i hi => h.mem_range.2 ⟨i,h.entry_value fs hi⟩),?_,?_⟩,atStage⟩
  · intro i hi
    obtain ⟨hu,iu⟩ := above i hi
    rw [atStage i hi _ hu iu]
    exact T.mem b hb i hi _ (cof.1 _ hu) iu _ (mem _ hu)
  · intro i hi j hj ij
    obtain ⟨hu,ju⟩ := above j hj
    rw [atStage j hj _ hu ju,atStage i hi _ hu (fun x m => ju x (ij x m))]
    exact T.comp b hb i hi j hj _ (cof.1 _ hu) ij ju _ (mem _ hu)

end InverseSystems
end Cotorsion.GBC.Wilson.DirectedSet
