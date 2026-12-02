import WvpCpc.GBC.LosingStrategy
import WvpCpc.GBC.HullOperations
import WvpCpc.GBC.GameCollapseThread

namespace Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
open InverseSystem.Material InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D B : M} (T : InverseSystems h D B) (b : M)
noncomputable section
open scoped Classical

private theorem directed_of_countable (N : NaturalNumbers h) {J : M}
    (upper : ∀ K, SubsetOf r K J → CardLE h K N.set → ∃ i, r i J ∧ ∀ j, r j K → SubsetOf r j i) :
    Directed (r:=r) J ∧ ∀ f, IsFunction r N.set J f → ∃ j, r j J ∧ ∀ n, r n N.set → SubsetOf r (h.value f n) j := by
  constructor
  · intro a ma b mb
    let K := h.unionPair (h.upair a a) (h.upair b b)
    have sub : SubsetOf r K J := fun _ m => (h.mem_unionPair.1 m).elim
      (fun m => (or_self_iff.1 (h.mem_upair.1 m)) ▸ ma) (fun m => (or_self_iff.1 (h.mem_upair.1 m)) ▸ mb)
    have inf : SubsetOf r N.set N.set := fun _ m => m
    obtain ⟨i,mi,ub⟩ := upper K sub (CardLE.union_pair N N.ordinal inf (CardLE.singleton N inf _) (CardLE.singleton N inf _))
    exact ⟨i,mi,ub a (h.mem_unionPair.2 (Or.inl (h.mem_upair.2 (Or.inl rfl)))),ub b (h.mem_unionPair.2 (Or.inr (h.mem_upair.2 (Or.inl rfl))))⟩
  · intro f ff
    let cf := (h.classMap_const f).apply h h.classMap_id
    have eqn : h.range f = h.classImage cf N.set := h.extensional _ _ (fun _ => (word_range ff).trans (h.mem_classImage cf _ _).symm)
    obtain ⟨j,mj,bd⟩ := upper (h.range f) (fun x mx => by obtain ⟨n,mn,rfl⟩ := (word_range ff).1 mx; exact h.value_mem ff mn)
      (eqn ▸ CardLE.image_le cf)
    exact ⟨j,mj,fun n mn => bd _ ((word_range ff).2 ⟨n,mn,rfl⟩)⟩

/-- Player II has a winning position over each first stage. The coefficient ring
is countable and restriction does not increase the number of disagreements. -/
theorem exists_winning_lift (k : Coefficients h) (mb : r b B) (count : CardLE h k.carrier k.naturals.set)
    {I : M → M} (cI : h.ClassMap I) (obj : ∀ i, r i D → T.obj b i = coefficients k (I i))
    (contract : ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → ∀ v, r v (T.obj b j) →
      ∀ w, r w (T.obj b j) → CardLE h (errorSet (h:=h) (I i) (T.res b i j v) (T.res b i j w)) (errorSet (h:=h) (I j) v w))
    (upper : ∀ Z, SubsetOf r Z D → CardLE h Z k.naturals.omegaOne → ∃ j, r j D ∧ ∀ i, r i Z → SubsetOf r i j) :
    ∀ i, r i D → ∃ x, T.Wins b i x := by
  intro start mstart
  obtain ⟨f,cf,attack⟩ := (T.game b).losing_strategy
  let ops : Fin 7 → M → M := ![id,f,fun p => zero k (I (h.first p)),fun p => basis k (I (h.first p)) (h.second p),
    fun p => h.bin (add k (I (h.first p))) (h.first (h.second p)) (h.second (h.second p)),
    fun p => h.bin (smul k (I (h.first p))) (h.first (h.second p)) (h.second (h.second p)),
    fun p => T.res b (h.first p) (h.first (h.second p)) (h.second (h.second p))]
  let idx := h.classMap_first.comp h cI
  let fst := h.classMap_second.comp h h.classMap_first
  let snd := h.classMap_second.comp h h.classMap_second
  have cops (i : Fin 7) : h.ClassMap (ops i) := by
    fin_cases i
    · exact h.classMap_id
    · exact cf
    · exact idx.comp h (zero_class k)
    · exact basis_class k idx h.classMap_second
    · exact ((idx.comp h (add_class k)).apply h fst).apply h snd
    · exact ((idx.comp h (smul_class k)).apply h fst).apply h snd
    · exact T.res_class (h.classMap_const _) h.classMap_first fst snd
  let V (p : M) := coefficients k (I (h.first p))
  let aux (p : M) := if r (h.second p) (V p) then support k (I (h.first p)) (h.second p) else h.emptySet
  have caux : h.ClassMap aux := Model.ClassMap.ite h (h.classMap_second.membership h (idx.comp h (carrier_class k.naturals k.fields)))
    (support_class k idx h.classMap_second) (h.classMap_const _)
  have small (p : M) : CardLE h (aux p) k.naturals.set := by
    by_cases m : r (h.second p) (V p)
    · obtain ⟨n,mn,g,small⟩ := support_finite k m
      rw [show aux p = _ from if_pos m]
      exact (show CardLE h _ _ from ⟨g,small⟩).trans (CardLE.of_subset (k.naturals.ordinal.1 _ mn))
    · rw [show aux p = h.emptySet from if_neg m]
      exact CardLE.of_subset (fun x mx => (h.not_mem_empty x mx).elim)
  let S (p : M) := h.unionPair k.carrier (aux p)
  obtain ⟨H,ms,cl,sets,⟨A,mA,above⟩,ub⟩ := k.naturals.hull_for_operations D start ops cops
    (S:=S) (h.classMap_unionPair (h.classMap_const _) caux) (fun p => CardLE.union_pair _ k.naturals.ordinal (fun _ m => m) count (small p)) upper
  let J := h.interSet D H
  have sub : SubsetOf r J D := fun _ m => (h.mem_interSet.1 m).1
  have inH {i : M} (mi : r i J) : r i H := (h.mem_interSet.1 mi).2
  have pair {x y : M} (mx : r x H) (my : r y H) : r (h.opair x y) H := cl 0 x mx y my
  have vals {i v : M} (mi : r i J) (mv : r v (T.obj b i)) (vh : r v H) : SubsetOf r (support k (I i) v) H := by
    have good : r (h.second (h.opair i v)) (V (h.opair i v)) := by simpa [V,obj i (sub i mi)] using mv
    intro a ma
    apply sets i (inH mi) v vh a (h.mem_unionPair.2 (Or.inr ?_))
    simpa only [aux,if_pos good,h.first_pair,h.second_pair] using ma
  have represented {i v : M} (mi : r i J) (mv : r v (T.obj b i)) (sv : SubsetOf r (support k (I i) v) H) : r v H := by
    let U := h.interSet (coefficients k (I i)) H
    have submod : Closed (h:=h) U k.fields (fields k (I i)) := by
      refine ⟨fun x mx => (h.mem_interSet.1 mx).1,h.mem_interSet.2 ⟨zero_mem k _,?_⟩,?_,?_⟩
      · simpa [ops] using cl 2 i (inH mi) i (inH mi)
      · intro x mx y my
        refine h.mem_interSet.2 ⟨h.bin_mem (add_function k _) (h.mem_interSet.1 mx).1 (h.mem_interSet.1 my).1,?_⟩
        simpa [ops] using cl 4 i (inH mi) (h.opair x y) (pair (h.mem_interSet.1 mx).2 (h.mem_interSet.1 my).2)
      · intro a ma x mx
        have mh := sets start ms start ms a (h.mem_unionPair.2 (Or.inl ma))
        refine h.mem_interSet.2 ⟨h.bin_mem (smul_function k _) ma (h.mem_interSet.1 mx).1,?_⟩
        have v := cl 5 i (inH mi) (h.opair a x) (pair mh (h.mem_interSet.1 mx).2)
        change r (h.bin (smul k (I (h.first _))) (h.first (h.second _)) (h.second (h.second _))) H at v
        simpa only [h.first_pair,h.second_pair] using v
    let w : Vector k (I i) := ⟨v,obj i (sub _ mi) ▸ mv⟩
    apply (h.mem_interSet.1 (mem_of_basis k submod w ?_)).2
    intro a nz
    have ma := sv a.1 ((mem_support k).2 ⟨a.2,fun eqn => nz (Subtype.ext eqn)⟩)
    exact h.mem_interSet.2 ⟨(basisVector k a).2,by simpa [ops] using cl 3 i (inH mi) a.1 ma⟩
  have mJ : r start J := h.mem_interSet.2 ⟨mstart,ms⟩
  obtain ⟨dir,seq⟩ := directed_of_countable k.naturals ub
  obtain ⟨s,hs,supp⟩ := T.coherent_projections b k mb cI obj contract sub ⟨start,mJ⟩ dir seq mA above (h.classMap_const H) (by
    intro i mi j mj ij v mv sv
    apply vals mi (T.mem b mb i (sub _ mi) j (sub _ mj) ij v mv)
    have hv := cl 6 i (inH mi) (h.opair j v) (pair (inH mj) (represented mj mv sv))
    change r (T.res b (h.first _) (h.first (h.second _)) (h.second (h.second _))) H at hv
    simpa only [h.first_pair,h.second_pair] using hv)
  refine ⟨h.value s start,T.wins_of_section b sub hs (f:=f) (fun i mi lose => ?_) attack start mJ⟩
  have p := (T.pair_mem_positions b).2 ⟨sub _ mi,hs.mem _ mi⟩
  have legal := (attack _ p lose).1
  change r _ (cone (h:=h) D (h.first (h.opair i (h.value s i)))) at legal
  exact h.mem_interSet.2 ⟨(mem_cone.1 legal).1,cl 1 i (inH mi) _ (represented mi (hs.mem _ mi) (supp _ mi))⟩

/-- The game dichotomy for a system of coefficient vectors whose basis
restrictions lift disagreements. -/
theorem DifferenceSupports.section_or_collapse_of_errors {T : InverseSystems h D B} {b : M}
    (S : T.DifferenceSupports b) (k : Coefficients h) (mb : r b B) (count : CardLE h k.carrier k.naturals.set)
    (cb : h.ClassMap S.basis) (obj : ∀ i, r i D → T.obj b i = coefficients k (S.basis i))
    (err : ∀ i, r i D → ∀ x, r x (T.obj b i) → ∀ y, r y (T.obj b i) → S.support i x y = errorSet (h:=h) (S.basis i) x y)
    (upper : ∀ Z, SubsetOf r Z D → CardLE h Z k.naturals.omegaOne → ∃ j, r j D ∧ ∀ i, r i Z → SubsetOf r i j)
    {X : M} (request : ∀ i, r i D → ∀ v, r v X → ∃ j, r j D ∧ SubsetOf r i j ∧ r v j) :
    (∃ f, T.Section b f) ∨ Nonempty (S.CollapseThread k.naturals X) := by
  apply S.section_or_collapse _ request
  apply T.exists_winning_lift b k mb count cb obj _ upper
  intro i mi j mj ij v mv w mw
  rw [← err i mi _ (T.mem b mb i mi j mj ij v mv) _ (T.mem b mb i mi j mj ij w mw),← err j mj v mv w mw]
  let cf := S.point_class (h.classMap_const i) (h.classMap_const j) h.classMap_id
  obtain ⟨f,inj,_⟩ := support_injection cf (fun _ mc => S.lift mi mj ij mv mw mc)
  exact ⟨f,inj⟩

end
end Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
