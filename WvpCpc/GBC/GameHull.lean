import WvpCpc.GBC.CountableHulls
import WvpCpc.GBC.CofinalSections

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

theorem singleton_class {f : M → M} (cf : h.ClassMap f) : h.ClassMap (fun x => h.upair (f x) (f x)) := by
  have e (x : M) : h.unionSet (h.opair x x) = h.upair x x := by
    apply h.extensional
    intro y
    simp only [h.mem_unionSet,Model.opair,h.mem_upair,or_self_iff,exists_eq_left]
  simpa only [Function.comp_def,e] using (cf.pair h cf).comp h h.classMap_unionSet

/-- The hull in the game of Theorem 3.1. Countable subsets of D ∩ H have
upper bounds in D ∩ H, and D ∩ H has an upper bound in D. -/
theorem exists_closed_hull (D start : M) {op : M → M → M}
    (co : h.ClassMap (fun p => op (h.first p) (h.second p)))
    (smallop : ∀ x y, CardLE h (op x y) N.set)
    (upper : ∀ S, SubsetOf r S D → CardLE h S N.omegaOne → ∃ j, r j D ∧ ∀ i, r i S → SubsetOf r i j) :
    ∃ H, r start H ∧ CardLE h H N.omegaOne ∧
      (∀ x, r x H → ∀ y, r y H → SubsetOf r (op x y) H) ∧
      (∃ j, r j D ∧ ∀ i, r i (h.interSet D H) → SubsetOf r i j) ∧
      ∀ K, SubsetOf r K (h.interSet D H) → CardLE h K N.set →
        ∃ j, r j (h.interSet D H) ∧ ∀ i, r i K → SubsetOf r i j := by
  let P := {p | r (h.second p) D ∧ ∀ i, r i (h.interSet D (h.first p)) → SubsetOf r i (h.second p)}
  have cP : P ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    (h.all_mem_class (h.classMap_interSet (h.classMap_const _) h.classMap_first)
      (h.subset_class h.classMap_second (h.classMap_first.comp h h.classMap_second)))
  obtain ⟨u,cu,pick⟩ := h.choiceMap cP
  have rel (K j : M) : Rel r P K j ↔ r j D ∧ ∀ i, r i (h.interSet D K) → SubsetOf r i j := by simp [P,h.rel_iff]
  have widen := CardLE.of_subset (h:=h) N.omega_subset_omegaOne
  have ub {K : M} (sK : CardLE h K N.set) : r (u K) D ∧ ∀ i, r i (h.interSet D K) → SubsetOf r i (u K) := by
    obtain ⟨j,hj⟩ := upper (h.interSet D K) (fun _ m => (h.mem_interSet.1 m).1)
      ((CardLE.of_subset (fun _ m => (h.mem_interSet.1 m).2)).trans (sK.trans widen))
    exact (rel _ _).1 (pick K ⟨j,(rel _ _).2 hj⟩)
  let ops (K : M) := h.unionSet (h.classImage co (h.product K K))
  let step (K : M) := h.unionPair K (h.unionPair (h.upair (u K) (u K)) (ops K))
  have cstep : h.ClassMap step := h.classMap_unionPair h.classMap_id (h.classMap_unionPair (singleton_class cu)
    ((h.classMap_classImage co (h.classMap_product h.classMap_id h.classMap_id)).comp h h.classMap_unionSet))
  have idsub : SubsetOf r N.set N.set := fun _ m => m
  have stepSmall (K : M) (sK : CardLE h K N.set) : CardLE h (step K) N.set := by
    have size := (sK.prod sK).trans (ModelOps.square_injection h N N.ordinal idsub)
    exact CardLE.union_pair N N.ordinal idsub sK (CardLE.union_pair N N.ordinal idsub (CardLE.singleton N idsub _)
      (CardLE.indexed_union N co N.ordinal idsub size (fun _ _ => smallop _ _)))
  obtain ⟨H,mH,size,cover⟩ := N.countable_hull start cstep (fun _ _ m => h.mem_unionPair.2 (Or.inl m)) stepSmall
  refine ⟨H,mH,size,?_,upper _ (fun _ m => (h.mem_interSet.1 m).1) ((CardLE.of_subset (fun _ m => (h.mem_interSet.1 m).2)).trans size),?_⟩
  · intro x mx y my
    let K := h.unionPair (h.upair x x) (h.upair y y)
    have kH : SubsetOf r K H := fun z mz => by
      rcases h.mem_unionPair.1 mz with m | m
      · exact (or_self_iff.1 (h.mem_upair.1 m)) ▸ mx
      · exact (or_self_iff.1 (h.mem_upair.1 m)) ▸ my
    obtain ⟨A,kA,_,sH⟩ := cover K kH (CardLE.union_pair N N.ordinal idsub (CardLE.singleton N idsub _) (CardLE.singleton N idsub _))
    have xy := h.pair_mem_product.2 ⟨kA x (h.mem_unionPair.2 (Or.inl (h.mem_upair.2 (Or.inl rfl)))),
      kA y (h.mem_unionPair.2 (Or.inr (h.mem_upair.2 (Or.inl rfl))))⟩
    intro z mz
    apply sH z (h.mem_unionPair.2 (Or.inr (h.mem_unionPair.2 (Or.inr ((h.mem_unionSet _ _).2 ⟨_,_,mz⟩)))))
    exact (h.mem_classImage co _ _).2 ⟨h.opair x y,xy,by simp⟩
  · intro K sub count
    obtain ⟨A,kA,sA,sH⟩ := cover K (fun x mx => (h.mem_interSet.1 (sub x mx)).2) count
    refine ⟨u A,h.mem_interSet.2 ⟨(ub sA).1,sH _ (h.mem_unionPair.2 (Or.inr (h.mem_unionPair.2 (Or.inl (h.mem_upair.2 (Or.inl rfl))))))⟩,?_⟩
    exact fun i mi => (ub sA).2 i (h.mem_interSet.2 ⟨(h.mem_interSet.1 (sub i mi)).1,kA _ mi⟩)

end
end Cotorsion.GBC.Wilson.NaturalNumbers
