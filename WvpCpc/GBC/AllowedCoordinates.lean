import WvpCpc.GBC.AffineExceptions
import WvpCpc.GBC.FinitePowersets

namespace Cotorsion.GBC.BoundedGraph.Charts.Translations
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} {D : Charts (h := h) H I S} {F : Presheaf h} {k : Coefficients h} {z : M}
variable (T : D.Translations F k z)
local notation "J" => smallSubsets h H I
local notation "B" => D.reducedBasis F z
noncomputable section
open scoped Classical

/-- A section of the projected system over a, b, with all parameters free. -/
structure SectionAt (a b s : M) : Prop where
  func : IsFunction r (cone (h := h) J a) (h.range s) s
  mem : ∀ i, r i (cone (h := h) J a) → r (h.value s i) (fixed (D := D) (F := F) (k := k) (z := z) a b i)
  restrict : ∀ i, r i (cone (h := h) J a) → ∀ j, r j (cone (h := h) J a) → SubsetOf r i j →
    T.restrict a b i j (h.value s j) = h.value s i

theorem sectionAt_class {a b s : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) (cs : h.ClassMap s) :
    {p | T.SectionAt (a p) (b p) (s p)} ∈ classes := by
  let cD := ca.comp h (cone_class J)
  have cf := cs.membership h (ModelOps.classMap_functions h cD (cs.comp h h.classMap_range))
  have cm : {p | ∀ i, r i (cone (h := h) J (a p)) → r (h.value (s p) i)
      (fixed (D := D) (F := F) (k := k) (z := z) (a p) (b p) i)} ∈ classes :=
    h.all_mem_class cD (((h.classMap_first.comp h cs).apply h h.classMap_second).membership h
      (fixed_map (h.classMap_first.comp h ca) (h.classMap_first.comp h cb) h.classMap_second))
  have cr : {p | ∀ i, r i (cone (h := h) J (a p)) → ∀ j, r j (cone (h := h) J (a p)) → SubsetOf r i j →
      T.restrict (a p) (b p) i j (h.value (s p) j) = h.value (s p) i} ∈ classes := by
    apply h.all_mem_class cD
    apply h.all_mem_class (h.classMap_first.comp h cD)
    let p := h.classMap_first.comp h h.classMap_first
    let i := h.classMap_first.comp h h.classMap_second
    let j := h.classMap_second
    let s' := p.comp h cs
    exact h.implication_class (h.subset_class i j) ((T.restrict_class (p.comp h ca) (p.comp h cb) i j (s'.apply h j)).equalizer h (s'.apply h i))
  convert h.class_conj cf (h.class_conj cm cr) using 1
  ext p
  change T.SectionAt _ _ _ ↔ r (s p) (h.functions _ _) ∧ _ ∧ _
  rw [h.mem_functions]
  exact ⟨fun v => ⟨v.func,v.mem,v.restrict⟩,fun ⟨f,m,v⟩ => ⟨f,m,v⟩⟩

def Consistent (a v : M) := ∀ b, r b (B a) → ∀ s, T.SectionAt a b s → h.value v b = h.value (h.value s a) b

theorem consistent_class {a v : M → M} (ca : h.ClassMap a) (cv : h.ClassMap v) : {p | T.Consistent (a p) (v p)} ∈ classes := by
  apply h.all_mem_class (ca.comp h (D.reducedBasis_class F z))
  let p := h.classMap_first.comp h h.classMap_first
  let b := h.classMap_first.comp h h.classMap_second
  have c := h.implication_class (T.sectionAt_class (p.comp h ca) b h.classMap_second)
    (((p.comp h cv).apply h b).equalizer h ((h.classMap_second.apply h (p.comp h ca)).apply h b))
  simpa only [Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair] using h.all_pairs_class c

def allowed (a : M) := h.classSection (T.consistent_class h.classMap_first h.classMap_second) a (coefficients k (B a))

theorem allowed_class : h.ClassMap T.allowed := h.classMap_classSection _ h.classMap_id
  ((D.reducedBasis_class F z).comp h (carrier_class k.naturals k.fields))

theorem mem_allowed {a v : M} : r v (T.allowed a) ↔ r v (coefficients k (B a)) ∧ T.Consistent a v := by
  simp only [allowed,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H) (mz : r z (F.obj H)) {a : M} (ha : r a (smallSubsets h H I))

theorem sectionAt_iff {b s : M} : T.SectionAt a b s ↔ (T.systems sub gH mz ha).Section b s :=
  ⟨fun q => ⟨q.func,q.mem,q.restrict⟩,fun q => ⟨q.func,q.mem,q.restrict⟩⟩

include sub gH mz ha in
theorem allowed_nonempty (dir : Directed (r := r) J) (bounded : BoundedSubadditive k.naturals J) (zero : D.LinearSectionsZero F k z) :
    ∃ v, r v (T.allowed a) := by
  let system := T.systems sub gH mz ha
  let origin' := origin (D := D) (F := F) (k := k) (z := z)
  let E := system.exceptions origin' (fun cb ci => origin_class cb ci) a
  have mE := T.finite_bad sub gH mz ha dir bounded
  obtain ⟨n,hn,f,_,onto⟩ := mE
  have bad (b : M) : r b E ↔ r b (B a) ∧ ¬system.Through origin' a b := system.mem_exceptions _ _
  let C := {p | T.SectionAt a (h.first p) (h.second p)}
  have cc : C ∈ classes := T.sectionAt_class (h.classMap_const _) h.classMap_first h.classMap_second
  obtain ⟨s,cs,pick⟩ := h.choiceMap cc
  have rel (b t : M) : Rel r C b t ↔ T.SectionAt a b t := by simp [C,h.rel_iff]
  have chosen (b : M) (ex : ∃ t, T.SectionAt a b t) : T.SectionAt a b (s b) := by
    obtain ⟨t,ht⟩ := ex
    exact (rel b _).1 (pick b ⟨t,(rel b t).2 ht⟩)
  have ca : r a (cone (h := h) J a) := mem_cone.2 ⟨ha,fun _ m => m⟩
  let q (b : M) := if ∃ t, T.SectionAt a b t then h.value (h.value (s b) a) b else k.zero
  have cq : h.ClassMap q := Model.ClassMap.ite h (h.exists_class cc) ((cs.apply h (h.classMap_const _)).apply h h.classMap_id) (h.classMap_const _)
  have agree (b t : M) (ht : T.SectionAt a b t) : q b = h.value (h.value t a) b := by
    have ex := Exists.intro t ht
    have eq := T.section_unique sub gH mz ha dir zero ((T.sectionAt_iff sub gH mz ha).1 (chosen b ex)) ((T.sectionAt_iff sub gH mz ha).1 ht)
    simp only [q,if_pos ex,eq]
  obtain ⟨_,v,fv,ev,_⟩ := cq.onSet h (B a)
  apply Exists.intro v
  apply T.mem_allowed.2
  constructor
  · apply (mem_carrier k.naturals k.fields).2
    have fb : IsFunction r n (B a) f := Model.IsFunction_mono onto.func (fun b eb => ((bad b).1 eb).1)
    refine ⟨h.IsFunction_of_values fv (fun b mb => ?_),f,k.naturals.mem_words.2 ⟨n,hn,fb⟩,?_⟩
    · rw [ev b mb]
      by_cases ex : ∃ t, T.SectionAt a b t
      · rw [agree _ _ (chosen b ex)]
        exact h.value_mem (isFunction k.naturals k.fields (mem_fixed.1 ((chosen b ex).mem a ca)).1) mb
      · simpa only [q,if_neg ex] using k.axioms.zero_mem
    · intro b mb nz
      apply (word_range onto.func).2
      apply onto.onto
      apply (bad b).2
      refine ⟨mb,?_⟩
      rintro ⟨t,ht,e⟩
      apply nz
      have eq := agree _ _ ((T.sectionAt_iff sub gH mz ha).2 ht)
      rw [ev _ mb,eq,e]
      exact congrArg Subtype.val (coeff_zero k ⟨b,mb⟩)
  · exact fun b mb t ht => (ev b mb).trans (agree b t ht)

end
end Cotorsion.GBC.BoundedGraph.Charts.Translations
