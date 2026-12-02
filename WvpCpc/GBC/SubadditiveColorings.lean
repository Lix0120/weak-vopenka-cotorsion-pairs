import WvpCpc.GBC.DiscrepancyColoring
import WvpCpc.GBC.FiniteInverseLimit

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def Cofinal (D H : M) := SubsetOf r H D ∧ ∀ i, r i D → ∃ j, r j H ∧ SubsetOf r i j

def Directed (D : M) := ∀ i, r i D → ∀ j, r j D → ∃ k, r k D ∧ SubsetOf r i k ∧ SubsetOf r j k

abbrev color (c i j : M) := h.value c (h.opair i j)

def Triangle (c i j k : M) := SubsetOf r (color (h := h) c i k) (h.unionPair (color (h := h) c i j) (color (h := h) c j k)) ∧
  SubsetOf r (color (h := h) c i j) (h.unionPair (color (h := h) c i k) (color (h := h) c j k))

def BoundedSubadditive (N : NaturalNumbers h) (D : M) := ∀ c, IsFunction r (h.product D D) N.set c →
  (∀ i, r i D → color (h := h) c i i = h.emptySet) →
  (∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k → Triangle (h := h) c i j k) →
  ∃ H, Cofinal (r := r) D H ∧ ∃ m, r m N.set ∧
    ∀ i, r i H → ∀ j, r j H → SubsetOf r i j → SubsetOf r (color (h := h) c i j) m

private theorem strict_class : {p | SubsetOf r (h.first p) (h.second p) ∧ h.first p ≠ h.second p} ∈ classes :=
  h.class_conj (h.subset_class h.classMap_first h.classMap_second) (h.class_neg (h.classMap_first.equalizer h h.classMap_second))

/-- The set D^[2] of strictly comparable pairs. -/
def strictPairs (D : M) := (h.separation _ (strict_class (h := h)) (h.product D D)).choose

theorem mem_strictPairs {D i j : M} : r (h.opair i j) (strictPairs (h := h) D) ↔
    (r i D ∧ r j D) ∧ SubsetOf r i j ∧ i ≠ j := by
  simp only [strictPairs,(h.separation _ strict_class _).choose_spec,h.pair_mem_product,
    Set.mem_setOf_eq,h.first_pair,h.second_pair]

def Subadditive (D c : M) := ∀ i, r i D → ∀ j, r j D → ∀ k, r k D →
  SubsetOf r i j → i ≠ j → SubsetOf r j k → j ≠ k → Triangle (h := h) c i j k

def StronglyUnbounded (N : NaturalNumbers h) (D c : M) := ∀ H, Cofinal (r := r) D H →
  ∀ m, r m N.set → ∃ i, r i H ∧ ∃ j, r j H ∧ SubsetOf r i j ∧ i ≠ j ∧ r m (color (h := h) c i j)

/-- The coloring hypothesis on D^[2] gives a bound for the extension with diagonal zero. -/
theorem bounded_of_no_stronglyUnbounded (N : NaturalNumbers h) {D : M}
    (hyp : ¬∃ f, IsFunction r (strictPairs (h := h) D) N.set f ∧ Subadditive (h := h) D f ∧ StronglyUnbounded N D f) :
    BoundedSubadditive N D := by
  classical
  intro c fc diag tri
  let P := strictPairs (h := h) D
  let f := h.restrict c P
  have ff : IsFunction r P N.set f := h.restrict_function (fun t ht =>
    h.value_mem fc (((h.separation _ strict_class _).choose_spec t).1 ht).1)
  have e {i j : M} (mi : r i D) (mj : r j D) (ij : SubsetOf r i j) (ne : i ≠ j) :
      color (h := h) f i j = color (h := h) c i j := h.restrict_value c (mem_strictPairs.2 ⟨⟨mi,mj⟩,ij,ne⟩)
  have sub : Subadditive (h := h) D f := by
    intro i mi j mj k mk ij ni jk nj
    have ik : SubsetOf r i k := fun x m => jk x (ij x m)
    have nik : i ≠ k := by
      rintro rfl
      exact ni (h.extensional _ _ (fun x => ⟨ij x,jk x⟩))
    simpa only [Triangle,e mi mj ij ni,e mj mk jk nj,e mi mk ik nik] using tri i mi j mj k mk ij jk
  have bounded : ¬ StronglyUnbounded N D f := fun bad => hyp ⟨f,ff,sub,bad⟩
  unfold StronglyUnbounded at bounded
  push_neg at bounded
  obtain ⟨H,cof,m,hm,bd⟩ := bounded
  refine ⟨H,cof,m,hm,fun i hi j hj ij => ?_⟩
  by_cases eq : i = j
  · subst j
    rw [diag i (cof.1 i hi)]
    exact fun x hx => (h.not_mem_empty x hx).elim
  · have val := h.value_mem fc (h.pair_mem_product.2 ⟨cof.1 _ hi,cof.1 _ hj⟩)
    have lt := bd i hi j hj ij eq
    rw [e (cof.1 _ hi) (cof.1 _ hj) ij eq] at lt
    apply (h.ordinal_subset (Model.ordinal_mem N.ordinal val) (Model.ordinal_mem N.ordinal hm)).2
    rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal val) (Model.ordinal_mem N.ordinal hm) with l | e | g
    · exact Or.inl l
    · exact Or.inr e
    · exact (lt g).elim

/-- Above a stage the same bound holds, by extension of a coloring by zero. -/
theorem BoundedSubadditive.cone (N : NaturalNumbers h) {D : M} (bounded : BoundedSubadditive N D) (a : M) :
    BoundedSubadditive N (cone (h := h) D a) := by
  classical
  intro c fc diag tri
  let T := DirectedSet.cone (h := h) D a
  let C := {p | r (h.first p) T ∧ r (h.second p) T}
  have cC : C ∈ classes := h.class_conj (h.classMap_first.membership h (h.classMap_const T))
    (h.classMap_second.membership h (h.classMap_const T))
  let g (p : M) := if p ∈ C then h.value c p else h.emptySet
  have cg : h.ClassMap g := by
    simpa only [g,id_eq,dite_eq_ite] using Model.ClassMap.ite h cC ((h.classMap_const c).apply h h.classMap_id) (h.classMap_const h.emptySet)
  obtain ⟨_,f,ff,ev,_⟩ := cg.onSet h (h.product D D)
  have val {i j : M} (hi : r i D) (hj : r j D) : color (h := h) f i j =
      if r i T ∧ r j T then color (h := h) c i j else h.emptySet := by
    simpa only [g,C,Set.mem_setOf_eq,h.first_pair,h.second_pair,color] using ev _ (h.pair_mem_product.2 ⟨hi,hj⟩)
  have typed := h.IsFunction_of_values ff (Z := N.set) (fun p hp => by
    obtain ⟨i,hi,j,hj,rfl⟩ := h.mem_product.1 hp
    change r (color (h := h) f i j) _
    rw [val hi hj]
    split_ifs with m
    · exact h.value_mem fc (h.pair_mem_product.2 m)
    · exact N.zero_mem)
  have diagonal (i : M) (hi : r i D) : color (h := h) f i i = h.emptySet := by
    rw [val hi hi]
    split_ifs with m
    · exact diag _ m.1
    · rfl
  have sub (i : M) (mi : r i D) (j : M) (mj : r j D) (k : M) (mk : r k D)
      (ij : SubsetOf r i j) (jk : SubsetOf r j k) : Triangle (h := h) f i j k := by
    by_cases ai : r i T
    · have aj : r j T := mem_cone.2 ⟨mj,fun t m => ij _ ((mem_cone.1 ai).2 t m)⟩
      have ak : r k T := mem_cone.2 ⟨mk,fun t m => jk _ ((mem_cone.1 aj).2 t m)⟩
      simpa only [Triangle,val mi mj,val mi mk,val mj mk,ai,aj,ak,and_self,if_true] using tri i ai j aj k ak ij jk
    · unfold Triangle
      rw [val mi mk,val mi mj,if_neg (fun e => ai e.1),if_neg (fun e => ai e.1)]
      exact ⟨fun t ht => (h.not_mem_empty t ht).elim,fun t ht => (h.not_mem_empty t ht).elim⟩
  obtain ⟨H,cof,m,hm,bd⟩ := bounded f typed diagonal sub
  refine ⟨h.interSet H T,⟨fun _ ht => (h.mem_interSet.1 ht).2,?_⟩,m,hm,?_⟩
  · intro i hi
    obtain ⟨j,hj,ij⟩ := cof.2 i (mem_cone.1 hi).1
    exact ⟨j,h.mem_interSet.2 ⟨hj,mem_cone.2 ⟨cof.1 _ hj,fun x hx => ij x ((mem_cone.1 hi).2 x hx)⟩⟩,ij⟩
  · intro i hi j hj ij
    obtain ⟨iH,iT⟩ := h.mem_interSet.1 hi
    obtain ⟨jH,jT⟩ := h.mem_interSet.1 hj
    have v := (val (cof.1 i iH) (cof.1 j jH)).trans (if_pos ⟨iT,jT⟩)
    exact v ▸ bd i iH j jH ij

end
end Cotorsion.GBC.Wilson.DirectedSet
