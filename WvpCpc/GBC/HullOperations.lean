import WvpCpc.GBC.GameHull

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

theorem finiteUnion_countable {n : ℕ} (f : Fin n → M) (small : ∀ i, CardLE h (f i) N.set) :
    CardLE h (h.finiteUnion f) N.set := by
  induction n with
  | zero => exact CardLE.of_subset (fun x mx => (h.not_mem_empty x mx).elim)
  | succ n ih => exact CardLE.union_pair N N.ordinal (fun _ m => m) (small 0) (ih (Fin.tail f) (fun i => small i.succ))

/-- Closure under each of finitely many class functions, and under a countable
set of values at each pair. -/
theorem hull_for_operations (D start : M) {n : ℕ} (f : Fin n → M → M) (cf : ∀ i, h.ClassMap (f i))
    {S : M → M} (cS : h.ClassMap S) (small : ∀ p, CardLE h (S p) N.set)
    (upper : ∀ Z, SubsetOf r Z D → CardLE h Z N.omegaOne → ∃ j, r j D ∧ ∀ i, r i Z → SubsetOf r i j) :
    ∃ H, r start H ∧
      (∀ i x, r x H → ∀ y, r y H → r (f i (h.opair x y)) H) ∧
      (∀ x, r x H → ∀ y, r y H → SubsetOf r (S (h.opair x y)) H) ∧
      (∃ j, r j D ∧ ∀ i, r i (h.interSet D H) → SubsetOf r i j) ∧
      ∀ K, SubsetOf r K (h.interSet D H) → CardLE h K N.set →
        ∃ j, r j (h.interSet D H) ∧ ∀ i, r i K → SubsetOf r i j := by
  let op (x y : M) := h.unionPair (S (h.opair x y))
    (h.finiteUnion (fun i => h.upair (f i (h.opair x y)) (f i (h.opair x y))))
  let pair := h.classMap_first.pair h h.classMap_second
  have c : h.ClassMap (fun p => op (h.first p) (h.second p)) := h.classMap_unionPair (pair.comp h cS)
    (h.classMap_finiteUnion (fun i => singleton_class (pair.comp h (cf i))))
  obtain ⟨H,mH,_,cl,A,dir⟩ := N.exists_closed_hull D start c (fun x y => CardLE.union_pair N N.ordinal (fun _ m => m)
    (small (h.opair x y)) (N.finiteUnion_countable _ (fun i => CardLE.singleton N (fun _ m => m) _))) upper
  refine ⟨H,mH,fun i x mx y my => cl x mx y my _ (h.mem_unionPair.2 (Or.inr ((h.mem_finiteUnion _ _).2
    ⟨i,h.mem_upair.2 (Or.inl rfl)⟩))),fun x mx y my z mz => cl x mx y my z (h.mem_unionPair.2 (Or.inl mz)),A,dir⟩

end
end Cotorsion.GBC.Wilson.NaturalNumbers
