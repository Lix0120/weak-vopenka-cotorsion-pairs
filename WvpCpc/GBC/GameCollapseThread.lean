import WvpCpc.GBC.CompatibleLiftGame
import WvpCpc.GBC.CollapsePaths

namespace Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D B : M} (T : InverseSystems h D B) (b : M)
noncomputable section

/-- The support of the difference of two lifts and the restriction of its basis elements. -/
structure DifferenceSupports where
  basis : M → M
  support : M → M → M → M
  point : M → M → M → M
  support_class : ∀ {i x y : M → M}, h.ClassMap i → h.ClassMap x → h.ClassMap y → h.ClassMap (fun p => support (i p) (x p) (y p))
  point_class : ∀ {i j c : M → M}, h.ClassMap i → h.ClassMap j → h.ClassMap c → h.ClassMap (fun p => point (i p) (j p) (c p))
  subset : ∀ {i x y}, r i D → r x (T.obj b i) → r y (T.obj b i) → SubsetOf r (support i x y) (basis i)
  nonempty : ∀ {i x y}, r i D → r x (T.obj b i) → r y (T.obj b i) → x ≠ y → ∃ c, r c (support i x y)
  self : ∀ {i c}, r i D → r c (basis i) → point i i c = c
  comp : ∀ {i j l c}, r i D → r j D → r l D → SubsetOf r i j → SubsetOf r j l → r c (basis l) →
    point i j (point j l c) = point i l c
  lift : ∀ {i j x y c}, r i D → r j D → SubsetOf r i j → r x (T.obj b j) → r y (T.obj b j) →
    r c (support i (T.res b i j x) (T.res b i j y)) → ∃ d, r d (support j x y) ∧ point i j d = c

namespace DifferenceSupports
variable {T b} (S : T.DifferenceSupports b)

structure CollapseThread (N : NaturalNumbers h) (X : M) where
  stage : M → M
  label : M → M
  stage_class : h.ClassMap stage
  label_class : h.ClassMap label
  stage_mem : ∀ p, r p (N.words X) → r (stage p) D
  label_mem : ∀ p, r p (N.words X) → r (label p) (S.basis (stage p))
  cover : ∀ p, r p (N.words X) → SubsetOf r (h.range p) (stage p)
  extend : ∀ p, r p (N.words X) → ∀ q, r q (N.words X) → SubsetOf r p q →
    SubsetOf r (stage p) (stage q) ∧ S.point (stage p) (stage q) (label q) = label p

private def state (i x y c : M) := h.opair (h.opair i x) (h.opair y c)
private abbrev idx (s : M) := h.first (h.first s)
private abbrev left (s : M) := h.second (h.first s)
private abbrev right (s : M) := h.first (h.second s)
private abbrev label (s : M) := h.second (h.second s)

private def Valid (s : M) := T.Wins b (idx (h := h) s) (left (h := h) s) ∧ T.Wins b (idx (h := h) s) (right (h := h) s) ∧
  r (label (h := h) s) (S.support (idx (h := h) s) (left (h := h) s) (right (h := h) s))

private theorem valid_class : {s | S.Valid s} ∈ classes := by
  let i := h.classMap_first.comp h h.classMap_first
  let x := h.classMap_first.comp h h.classMap_second
  let y := h.classMap_second.comp h h.classMap_first
  let c := h.classMap_second.comp h h.classMap_second
  exact h.class_conj (T.wins_class b i x) (h.class_conj (T.wins_class b i y) (c.membership h (S.support_class i x y)))

private theorem valid_basis {s : M} (v : S.Valid s) : r (label (h := h) s) (S.basis (idx (h := h) s)) := by
  obtain ⟨⟨i,mx⟩,_⟩ := (T.wins_iff b).1 v.1
  exact S.subset i mx ((T.wins_iff b).1 v.2.1).1.2 _ v.2.2

private def Extends (s t : M) := SubsetOf r (idx (h := h) s) (idx (h := h) t) ∧
  S.point (idx (h := h) s) (idx (h := h) t) (label (h := h) t)=label (h := h) s

private theorem extends_class {s t : M → M} (cs : h.ClassMap s) (ct : h.ClassMap t) : {z | S.Extends (s z) (t z)} ∈ classes := by
  let i := h.classMap_first.comp h h.classMap_first
  let c := h.classMap_second.comp h h.classMap_second
  exact h.class_conj (h.subset_class (cs.comp h i) (ct.comp h i)) ((S.point_class (cs.comp h i) (ct.comp h i) (ct.comp h c)).equalizer h (cs.comp h c))

theorem thread_of_difference (N : NaturalNumbers h) {X : M}
    (request : ∀ i, r i D → ∀ v, r v X → ∃ j, r j D ∧ SubsetOf r i j ∧ r v j)
    {i x y c : M} (wx : T.Wins b i x) (wy : T.Wins b i y) (mc : r c (S.support i x y)) :
    Nonempty (S.CollapseThread N X) := by
  have start : S.Valid (state (h := h) i x y c) := by simpa only [Valid,state,idx,left,right,label,h.first_pair,h.second_pair] using And.intro wx (And.intro wy mc)
  have stage {s : M} (ms : S.Valid s) := ((T.wins_iff b).1 ms.1).1.1
  have refl (s : M) (ms : S.Valid s) : S.Extends s s := ⟨fun _ m => m,S.self (stage ms) (S.valid_basis ms)⟩
  have trans (s t u : M) (ms : S.Valid s) (mt : S.Valid t) (mu : S.Valid u) (st : S.Extends s t) (tu : S.Extends t u) : S.Extends s u := by
    refine ⟨fun a ma => tu.1 a (st.1 a ma),?_⟩
    rw [← S.comp (stage ms) (stage mt) (stage mu) st.1 tu.1 (S.valid_basis mu),tu.2,st.2]
  have advance (s : M) (ms : S.Valid s) (v : M) (mv : r v X) : ∃ t, S.Valid t ∧ S.Extends s t ∧ r v (idx (h := h) t) := by
    obtain ⟨j,mj,ij,inside⟩ := request _ (stage ms) v mv
    obtain ⟨x',mx',ex,wx'⟩ := ((T.wins_iff b).1 ms.1).2 j mj ij
    obtain ⟨y',my',ey,wy'⟩ := ((T.wins_iff b).1 ms.2.1).2 j mj ij
    have cm : r (label (h := h) s) (S.support (idx (h := h) s) (T.res b (idx (h := h) s) j x') (T.res b (idx (h := h) s) j y')) := by rw [ex,ey]; exact ms.2.2
    obtain ⟨c',mc',ec⟩ := S.lift (stage ms) mj ij mx' my' cm
    refine ⟨state (h := h) j x' y' c',?_⟩
    simpa only [Valid,Extends,state,idx,left,right,label,h.first_pair,h.second_pair] using
      And.intro (And.intro wx' (And.intro wy' mc')) (And.intro (And.intro ij ec) inside)
  obtain ⟨f,cf,_,ok,cover,ext⟩ := N.collapse_path X S.valid_class start (domain := idx (h := h))
    (h.classMap_first.comp h h.classMap_first) (fun cs ct => S.extends_class cs ct) refl trans (fun _ _ _ _ e => e.1) advance
  exact ⟨⟨fun p => idx (h := h) (f p),fun p => label (h := h) (f p),
    cf.comp h (h.classMap_first.comp h h.classMap_first),cf.comp h (h.classMap_second.comp h h.classMap_second),
    fun p mp => stage (ok p mp),fun p mp => S.valid_basis (ok p mp),cover,ext⟩⟩

/-- Two incompatible winning replies give a branch in the nonbase part of the basis in the collapse. -/
theorem section_or_collapse (N : NaturalNumbers h) {X : M}
    (request : ∀ i, r i D → ∀ v, r v X → ∃ j, r j D ∧ SubsetOf r i j ∧ r v j)
    (wins : ∀ i, r i D → ∃ x, T.Wins b i x) : (∃ f, T.Section b f) ∨ Nonempty (S.CollapseThread N X) := by
  classical
  obtain ⟨x,cx,choose⟩ := h.choiceMap (T.wins_class b h.classMap_first h.classMap_second)
  have rel (i y : M) : Rel r {p | T.Wins b (h.first p) (h.second p)} i y ↔ T.Wins b i y := by simp [h.rel_iff]
  have win (i : M) (mi : r i D) : T.Wins b i (x i) := by
    obtain ⟨y,my⟩ := wins i mi
    exact (rel i _).1 (choose i ⟨y,(rel i y).2 my⟩)
  obtain ⟨_,f,ff,ev,_⟩ := cx.onSet h D
  by_cases compatible : ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → T.res b i j (x j)=x i
  · refine Or.inl ⟨f,⟨h.IsFunction_of_values ff (fun i mi => h.mem_range.2 ⟨i,h.entry_value ff mi⟩),?_,?_⟩⟩
    · exact fun i mi => (ev i mi).symm ▸ ((T.wins_iff b).1 (win i mi)).1.2
    · intro i mi j mj ij
      rw [ev i mi,ev j mj,compatible i mi j mj ij]
  · push_neg at compatible
    obtain ⟨i,mi,j,mj,ij,ne⟩ := compatible
    obtain ⟨y,my,agree,wy⟩ := ((T.wins_iff b).1 (win i mi)).2 j mj ij
    have diff : x j ≠ y := fun e => ne ((congrArg (T.res b i j) e).trans agree)
    obtain ⟨c,mc⟩ := S.nonempty mj ((T.wins_iff b).1 (win j mj)).1.2 my diff
    exact Or.inr (S.thread_of_difference N request (win j mj) wy mc)

end DifferenceSupports
end
end Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
