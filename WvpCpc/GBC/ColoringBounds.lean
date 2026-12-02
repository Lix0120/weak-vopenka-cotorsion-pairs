import WvpCpc.GBC.OneRingPrecover
import WvpCpc.GBC.GameHull
import WvpCpc.GBC.CardinalBounds

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

/-- A subadditive coloring of strict pairs extends by zero on the diagonal. -/
theorem no_stronglyUnbounded_of_bounded (N : NaturalNumbers h) {D : M} (bounded : BoundedSubadditive N D) :
    ¬ ∃ c, IsFunction r (strictPairs (h:=h) D) N.set c ∧ Subadditive (h:=h) D c ∧ StronglyUnbounded N D c := by
  rintro ⟨c,fc,sub,bad⟩
  let S := strictPairs (h:=h) D
  let g (p : M) := if r p S then h.value c p else h.emptySet
  have cg : h.ClassMap g := Model.ClassMap.ite h (h.classMap_id.membership h (h.classMap_const S))
    ((h.classMap_const c).apply h h.classMap_id) (h.classMap_const h.emptySet)
  obtain ⟨_,f,ff,ev,_⟩ := cg.onSet h (h.product D D)
  have fn := h.IsFunction_of_values ff (Z:=N.set) (fun p mp => by
    rw [ev p mp]
    change r (if r p S then h.value c p else h.emptySet) N.set
    split_ifs with m
    · exact h.value_mem fc m
    · exact N.zero)
  have diag (i : M) (mi : r i D) : color (h:=h) f i i=h.emptySet := by
    have ne : ¬r (h.opair i i) S := fun m => (mem_strictPairs.1 m).2.2 rfl
    exact (ev _ (h.pair_mem_product.2 ⟨mi,mi⟩)).trans (if_neg ne)
  have val {i j : M} (mi : r i D) (mj : r j D) (ij : SubsetOf r i j) (ne : i≠j) :
      color (h:=h) f i j=color (h:=h) c i j :=
    (ev _ (h.pair_mem_product.2 ⟨mi,mj⟩)).trans (if_pos (mem_strictPairs.2 ⟨⟨mi,mj⟩,ij,ne⟩))
  have tri (i : M) (mi : r i D) (j : M) (mj : r j D) (k : M) (mk : r k D)
      (ij : SubsetOf r i j) (jk : SubsetOf r j k) : Triangle (h:=h) f i j k := by
    by_cases e : i=j
    · subst j
      simp only [Triangle,diag i mi]
      exact ⟨fun _ m => h.mem_unionPair.2 (Or.inr m),fun x m => (h.not_mem_empty x m).elim⟩
    by_cases e' : j=k
    · subst k
      exact ⟨fun _ m => h.mem_unionPair.2 (Or.inl m),fun _ m => h.mem_unionPair.2 (Or.inl m)⟩
    have ik : SubsetOf r i k := fun x m => jk x (ij x m)
    have ne : i≠k := by
      rintro rfl
      exact e (h.extensional _ _ (fun x => ⟨ij x,jk x⟩))
    simpa only [Triangle,val mi mj ij e,val mj mk jk e',val mi mk ik ne] using sub i mi j mj k mk ij e jk e'
  obtain ⟨H,cof,n,mn,bound⟩ := bounded f fn diag tri
  obtain ⟨i,mi,j,mj,ij,ne,large⟩ := bad H cof n mn
  have b := bound i mi j mj ij
  rw [val (cof.1 _ mi) (cof.1 _ mj) ij ne] at b
  exact h.mem_irrefl n (b n large)

end
end Cotorsion.GBC.Wilson.DirectedSet

namespace Cotorsion.GBC.BoundedGraph
open Wilson Wilson.DirectedSet
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem upper_subsetsLE (N : NaturalNumbers h) {κ X A : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (sub : SubsetOf r A (subsetsLE h κ X)) (size : CardLE h A κ) :
    ∃ z, r z (subsetsLE h κ X) ∧ ∀ x, r x A → SubsetOf r x z := by
  have e : h.classImage h.classMap_id A=A := h.extensional _ _ (fun x =>
    (h.mem_classImage h.classMap_id _ _).trans ⟨fun ⟨y,my,eq⟩ => eq ▸ my,fun m => ⟨x,m,rfl⟩⟩)
  have bound := CardLE.indexed_union N h.classMap_id ok inf size (fun x mx => ((mem_subsetsLE h).1 (sub x mx)).2)
  rw [e] at bound
  refine ⟨h.unionSet A,(mem_subsetsLE h).2 ⟨?_,bound⟩,fun x mx y my => (h.mem_unionSet _ _).2 ⟨x,mx,my⟩⟩
  intro y my
  obtain ⟨x,mx,mem⟩ := (h.mem_unionSet _ _).1 my
  exact ((mem_subsetsLE h).1 (sub x mx)).1 y mem

theorem directed_subsetsLE (N : NaturalNumbers h) {κ X : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) :
    Directed (r:=r) (subsetsLE h κ X) := by
  intro a ma b mb
  obtain ⟨sa,fa⟩ := (mem_subsetsLE h).1 ma
  obtain ⟨sb,fb⟩ := (mem_subsetsLE h).1 mb
  exact ⟨h.unionPair a b,(mem_subsetsLE h).2 ⟨fun x m => (h.mem_unionPair.1 m).elim (sa x) (sb x),CardLE.union_pair N ok inf fa fb⟩,
    fun _ m => h.mem_unionPair.2 (Or.inl m),fun _ m => h.mem_unionPair.2 (Or.inr m)⟩

theorem cardLE_subsetsLE (N : NaturalNumbers h) {κ : M} (inf : SubsetOf r N.set κ) (X : M) :
    CardLE h X (subsetsLE h κ X) := by
  apply CardLE.of_classMap (NaturalNumbers.singleton_class h.classMap_id)
  · intro x mx
    exact (mem_subsetsLE h).2 ⟨fun y m => (show y=x from or_self_iff.1 (h.mem_upair.1 m)) ▸ mx,CardLE.singleton N inf x⟩
  · intro x _ y _ eq
    apply or_self_iff.1
    exact h.mem_upair.1 (eq ▸ h.mem_upair.2 (Or.inl rfl) : r x (h.upair y y))

end
end Cotorsion.GBC.BoundedGraph
