import WvpCpc.GBC.CofinalSections

namespace Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D B : M} (T : InverseSystems h D B)
variable (y : M → M → M) (cy : ∀ {b i : M → M}, h.ClassMap b → h.ClassMap i → h.ClassMap (fun p => y (b p) (i p)))
noncomputable section

include cy in
private theorem differs_class : {p | T.res (h.second p) (h.first (h.first p)) (h.second (h.first p))
    (y (h.second p) (h.second (h.first p))) ≠ y (h.second p) (h.first (h.first p))} ∈ classes := by
  let i := h.classMap_first.comp h h.classMap_first
  let j := h.classMap_first.comp h h.classMap_second
  let b := h.classMap_second
  exact h.class_neg ((T.res_class b i j (cy b j)).equalizer h (cy b i))

def differences (i j : M) := h.classSection (T.differs_class y cy) (h.opair i j) B

theorem differences_class {i j : M → M} (ci : h.ClassMap i) (cj : h.ClassMap j) :
    h.ClassMap (fun p => T.differences y cy (i p) (j p)) := h.classMap_classSection _ (ci.pair h cj) (h.classMap_const B)

theorem mem_differences {b i j : M} : r b (T.differences y cy i j) ↔ r b B ∧ T.res b i j (y b j) ≠ y b i := by
  simp only [differences,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

def Through (a b : M) := ∃ s, T.Section b s ∧ h.value s a = y b a

include cy in
theorem through_class {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) :
    {p | T.Through y (a p) (b p)} ∈ classes := by
  apply h.exists_class
  let a' := h.classMap_first.comp h ca
  let b' := h.classMap_first.comp h cb
  exact h.class_conj (T.section_class b' h.classMap_second) ((h.classMap_second.apply h a').equalizer h (cy b' a'))

def exceptions (a : M) := h.classSection (h.class_neg (T.through_class y cy h.classMap_first h.classMap_second)) a B

theorem mem_exceptions {a b : M} : r b (T.exceptions y cy a) ↔ r b B ∧ ¬T.Through y a b := by
  simp only [exceptions,h.mem_classSection,Set.mem_compl_iff,Set.mem_setOf_eq,h.first_pair,h.second_pair]

/-- Only finitely many b fail to have a compatible family through y(b,a), if the
restriction values differ at finitely many b on each comparable pair. -/
theorem finite_exceptions (N : NaturalNumbers h) (dir : Directed (r := r) D) (bounded : BoundedSubadditive N D)
    (ym : ∀ b, r b B → ∀ i, r i D → r (y b i) (T.obj b i))
    (finite : ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → ∃ n, N.HasSize (T.differences y cy i j) n)
    {a : M} (ma : r a D) : ∃ n, N.HasSize (T.exceptions y cy a) n := by
  classical
  by_contra no
  obtain ⟨u,inj⟩ := N.injection_of_not_finite no
  let b := h.value u
  have cb : h.ClassMap b := (h.classMap_const u).apply h h.classMap_id
  have bad (n : M) (mn : r n N.set) : r (b n) B ∧ ¬T.Through y a (b n) :=
    (T.mem_exceptions y cy).1 (h.value_mem inj.func mn)
  let C := {p | SubsetOf r (h.first (h.first p)) (h.second (h.first p)) ∧
    r (b (h.second p)) (T.differences y cy (h.first (h.first p)) (h.second (h.first p)))}
  let ci := h.classMap_first.comp h h.classMap_first
  let cj := h.classMap_first.comp h h.classMap_second
  have cc : C ∈ classes := h.class_conj (h.subset_class ci cj)
    ((h.classMap_second.comp h cb).membership h (T.differences_class y cy ci cj))
  let F (i j : M) := h.classSection cc (h.opair i j) N.set
  have cF : h.ClassMap (fun p => F (h.first p) (h.second p)) :=
    h.classMap_classSection cc (h.classMap_first.pair h h.classMap_second) (h.classMap_const N.set)
  have memF (i j n : M) : r n (F i j) ↔ r n N.set ∧ SubsetOf r i j ∧ r (b n) (T.differences y cy i j) := by
    simp only [F,h.mem_classSection,C,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  have fin (i : M) (hi : r i D) (j : M) (hj : r j D) : ∃ n, N.HasSize (F i j) n := by
    by_cases ij : SubsetOf r i j
    · obtain ⟨n,hn,_,_,sur⟩ := finite i hi j hj ij
      obtain ⟨_,back,_⟩ := sur.section_injection
      have m {x : M} (hx : r x (F i j)) := (memF i j x).1 hx
      have f : Injection h (F i j) (T.differences y cy i j) (h.restrict u (F i j)) :=
        ⟨h.restrict_function (fun _ hx => (m hx).2.2),fun x hx z hz e =>
          inj.inj x (m hx).1 z (m hz).1 (((h.restrict_value u hx).symm.trans e).trans (h.restrict_value u hz))⟩
      exact N.hasSize_of_injection hn (f.then_inj back)
    · have none (x : M) (m : r x (F i j)) : False := ij ((memF i j x).1 m).2.1
      exact N.hasSize_of_injection N.zero_mem (show Injection h (F i j) h.emptySet (h.identity (F i j)) from
        ⟨h.IsFunction_of_values (h.identity_function _) (fun x m => (none x m).elim),fun x m => (none x m).elim⟩)
  have triangle (i : M) (hi : r i D) (j : M) (hj : r j D) (k : M) (hk : r k D)
      (ij : SubsetOf r i j) (jk : SubsetOf r j k) (n : M) (abs : ¬r n (F j k)) :
      r n (F i j) ↔ r n (F i k) := by
    by_cases mn : r n N.set
    · have mb := (bad n mn).1
      have jk' : T.res (b n) j k (y (b n) k) = y (b n) j := by
        by_contra ne
        exact abs ((memF _ _ _).2 ⟨mn,jk,(T.mem_differences y cy).2 ⟨mb,ne⟩⟩)
      have same := (congrArg (T.res (b n) i j) jk').symm.trans
        (T.comp _ mb i hi j hj k hk ij jk _ (ym _ mb k hk))
      have ik : SubsetOf r i k := fun x m => jk x (ij x m)
      simp only [memF,T.mem_differences y cy,mn,ij,ik,mb,true_and,same]
    · simp only [memF,mn,false_and]
  obtain ⟨c,fc,val,sub,crit⟩ := N.discrepancy_coloring F cF fin (fun i _ j _ n m => ((memF i j n).1 m).1) triangle
  have diag (i : M) (hi : r i D) : color (h := h) c i i = h.emptySet := by
    rw [color,val i hi i hi]
    apply h.extensional
    intro x
    constructor
    · intro mx
      obtain ⟨n,mn,_⟩ := (h.mem_unionSet _ _).1 mx
      obtain ⟨mb,ne⟩ := (T.mem_differences y cy).1 ((memF i i n).1 mn).2.2
      exact (ne (T.self _ mb i hi _ (ym _ mb i hi))).elim
    · intro mx
      exact (h.not_mem_empty x mx).elim
  obtain ⟨H,cof,m,hm,bd⟩ := bounded c fc diag sub
  obtain ⟨j,hj,aj⟩ := cof.2 a ma
  let d := color (h := h) c a j
  have hd : r d N.set := h.value_mem fc (h.pair_mem_product.2 ⟨ma,cof.1 _ hj⟩)
  obtain ⟨n,mn,mn',dn⟩ : ∃ n, r n N.set ∧ r m n ∧ r d n := by
    rcases (h.ordinal_trichotomy (Model.ordinal_mem N.ordinal hm) (Model.ordinal_mem N.ordinal hd)) with l | e | g
    · exact ⟨_,N.succ hd,(h.mem_successor _ _).2 (Or.inr l),(h.mem_successor _ _).2 (Or.inl rfl)⟩
    · exact ⟨_,N.succ hd,e.symm ▸ (h.mem_successor d d).2 (Or.inl rfl),(h.mem_successor _ _).2 (Or.inl rfl)⟩
    · exact ⟨_,N.succ hm,(h.mem_successor _ _).2 (Or.inl rfl),(h.mem_successor _ _).2 (Or.inr g)⟩
  have mb := (bad n mn).1
  have agree (i : M) (hi : r i D) (j : M) (hj : r j D) (ij : SubsetOf r i j)
      (t : M) (bound : SubsetOf r (color (h := h) c i j) t) (lt : r t n) :
      T.res (b n) i j (y (b n) j) = y (b n) i := by
    by_contra ne
    exact crit i hi j hj _ _ bound lt ((memF i j n).2 ⟨mn,ij,(T.mem_differences y cy).2 ⟨mb,ne⟩⟩)
  obtain ⟨s,sec,ext⟩ := T.extend mb dir cof (cy (h.classMap_const (b n)) h.classMap_id)
    (fun i hi => ym _ mb i (cof.1 _ hi)) (fun i hi j hj ij => agree i (cof.1 _ hi) j (cof.1 _ hj) ij m (bd i hi j hj ij) mn')
  exact (bad n mn).2 ⟨s,sec,(ext a ma j hj aj).trans (agree a ma j (cof.1 _ hj) aj d (fun _ v => v) dn)⟩

end
end Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
