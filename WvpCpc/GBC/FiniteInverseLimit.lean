import WvpCpc.GBC.FiniteUltrafilters

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace DirectedSet
def cone (D i : M) := h.classSection (h.subset_class h.classMap_first h.classMap_second) i D
theorem mem_cone {D i j : M} : r j (cone (h:=h) D i) ↔ r j D ∧ SubsetOf r i j := by
  simp [cone,h.mem_classSection]
theorem cone_class (D : M) : h.ClassMap (cone (h:=h) D) :=
  h.classMap_classSection (h.subset_class h.classMap_first h.classMap_second) h.classMap_id (h.classMap_const D)

private theorem above_class (D : M) : {X | ∃ i, r i D ∧ SubsetOf r (cone (h:=h) D i) X} ∈ classes := by
  let C := {p | r (h.first p) D ∧ SubsetOf r (cone (h:=h) D (h.first p)) (h.second p)}
  have cc : C ∈ classes := h.class_conj (h.classMap_first.membership h (h.classMap_const D)) (h.subset_class
    (h.classMap_first.comp h (cone_class D)) h.classMap_second)
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := .ex 1 (.pred 0 (.pair (v 1) (v 0)))
  have d := h.formula_class φ (K:=fun _ => C) (fun _ => cc) (fun _ : Fin 1 => id) (fun _ => h.classMap_id)
  convert d using 1
  ext x
  simp [C,φ,v,SetFormula.interpret,SetTerm.interpret,Function.update]

theorem ultra_cones {D : M} (nonempty : ∃ i, r i D)
    (directed : ∀ i, r i D → ∀ j, r j D → ∃ k, r k D ∧ SubsetOf r i k ∧ SubsetOf r j k) :
    ∃ U, UltraOn h D U ∧ ∀ i, r i D → r (cone (h:=h) D i) U := by
  obtain ⟨F,mem⟩ := h.separation _ (above_class (h:=h) D) (h.powerSet D)
  have mf (X : M) : r X F ↔ SubsetOf r X D ∧ ∃ i, r i D ∧ SubsetOf r (cone (h:=h) D i) X := by simpa only [h.mem_powerSet] using mem X
  have tail (i : M) (mi : r i D) : r (cone (h:=h) D i) F := (mf _).2 ⟨fun _ m => (mem_cone.1 m).1,i,mi,fun _ m => m⟩
  have filt : FilterOn h D F := by
    obtain ⟨i₀,mi⟩ := nonempty
    refine ⟨fun _ m => ((mf _).1 m).1,(mf _).2 ⟨fun _ m => m,i₀,mi,fun _ m => (mem_cone.1 m).1⟩,?_,?_,?_⟩
    · intro emp
      obtain ⟨_,i,mi,c⟩ := (mf _).1 emp
      exact h.not_mem_empty i (c _ (mem_cone.2 ⟨mi,fun _ m => m⟩))
    · intro X mX Y xy yd
      obtain ⟨_,i,mi,ix⟩ := (mf _).1 mX
      exact (mf _).2 ⟨yd,i,mi,fun t mt => xy t (ix _ mt)⟩
    · intro X mX Y mY
      obtain ⟨xd,i,mi,ix⟩ := (mf _).1 mX
      obtain ⟨_,j,mj,jy⟩ := (mf _).1 mY
      obtain ⟨k,mk,ik,jk⟩ := directed i mi j mj
      refine (mf _).2 ⟨fun t mt => xd t (h.mem_interSet.1 mt).1,k,mk,fun t mt => ?_⟩
      obtain ⟨md,kt⟩ := mem_cone.1 mt
      exact h.mem_interSet.2 ⟨ix _ (mem_cone.2 ⟨md,fun x m => kt x (ik x m)⟩),jy _ (mem_cone.2 ⟨md,fun x m => kt x (jk x m)⟩)⟩
  obtain ⟨U,u,inc⟩ := filt.exists_ultra
  exact ⟨U,u,fun i mi => inc _ (tail i mi)⟩

/-- Any directed inverse system of nonempty internally finite sets has a section in the model. -/
theorem finite_inverse_limit (N : NaturalNumbers h) {D : M} (nonempty : ∃ i, r i D)
    (directed : ∀ i, r i D → ∀ j, r j D → ∃ k, r k D ∧ SubsetOf r i k ∧ SubsetOf r j k)
    {P : M → M} (cp : h.ClassMap P) {pull : M → M → M → M}
    (cf : h.ClassMap (fun t => pull (h.first (h.first t)) (h.second (h.first t)) (h.second t)))
    (fibers : ∀ i, r i D → ∃ x, r x (P i))
    (finite : ∀ i, r i D → ∃ n, r n N.set ∧ ∃ e, Surjection h n (P i) e)
    (map : ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → ∀ x, r x (P j) → r (pull i j x) (P i))
    (comp : ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k →
      ∀ x, r x (P k) → pull i j (pull j k x)=pull i k x) :
    ∃ z, IsFunction r D (h.unionSet (h.classImage cp D)) z ∧ (∀ i, r i D → r (h.value z i) (P i)) ∧
      ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → pull i j (h.value z j) = h.value z i := by
  obtain ⟨U,u,tail⟩ := ultra_cones (h:=h) nonempty directed
  let C := {p | r (h.second p) (P (h.first p))}
  have cc : C ∈ classes := h.classMap_second.membership h (h.classMap_first.comp h cp)
  obtain ⟨y,cy,pick⟩ := h.choiceMap cc
  have relC (i x : M) : Rel r C i x ↔ r x (P i) := by simp [C,h.rel_iff]
  have ym (j : M) (mj : r j D) : r (y j) (P j) := (relC j _).1 (pick j (by obtain ⟨x,mx⟩ := fibers j mj;exact ⟨x,(relC j x).2 mx⟩))
  let projected (i j : M) := pull i j (y j)
  have proj_class {i j : M → M} (ci : h.ClassMap i) (cj : h.ClassMap j) : h.ClassMap (fun t => projected (i t) (j t)) := by
    have pair := ((ci.pair h cj).pair h (cj.comp h cy)).comp h cf
    simpa only [Function.comp_def,h.first_pair,h.second_pair,projected] using pair
  let B := {t | projected (h.first (h.first t)) (h.second t)=h.second (h.first t)}
  have cb : B ∈ classes := (proj_class (h.classMap_first.comp h h.classMap_first) h.classMap_second).equalizer h (h.classMap_first.comp h h.classMap_second)
  let test (i x : M) := h.classSection cb (h.opair i x) (cone (h:=h) D i)
  have test_class : h.ClassMap (fun p => test (h.first p) (h.second p)) := h.classMap_classSection cb
    (h.classMap_first.pair h h.classMap_second) (h.classMap_first.comp h (cone_class D))
  have mt (i x j : M) : r j (test i x) ↔ r j (cone (h:=h) D i) ∧ projected i j=x := by simp [test,h.mem_classSection,B]
  have largeValue (i : M) (mi : r i D) : ∃ x, r x (P i) ∧ r (test i x) U := by
    obtain ⟨n,hn,e,se⟩ := finite i mi
    have c := proj_class (h.classMap_const i) h.classMap_id
    obtain ⟨x,mx,good⟩ := u.finite_value N (tail i mi) hn se c (fun j mj => map i mi j (mem_cone.1 mj).1 (mem_cone.1 mj).2 _ (ym j (mem_cone.1 mj).1))
    exact ⟨x,mx,(h.extensional _ _ (fun j => (FilterOn.mem_fiberOf c).trans (mt i x j).symm)) ▸ good⟩
  let L := {p | r (h.second p) (P (h.first p)) ∧ r (test (h.first p) (h.second p)) U}
  have cl : L ∈ classes := h.class_conj cc (test_class.membership h (h.classMap_const U))
  obtain ⟨a,ca,sel⟩ := h.choiceMap cl
  have rl (i x : M) : Rel r L i x ↔ r x (P i) ∧ r (test i x) U := by simp [L,h.rel_iff]
  have large (i : M) (mi : r i D) := (rl i _).1 (sel i (by obtain ⟨x,m⟩ := largeValue i mi;exact ⟨x,(rl i x).2 m⟩))
  obtain ⟨_,z,fz,ev,_⟩ := ca.onSet h D
  have mz (i : M) (mi : r i D) := (ev i mi).symm ▸ (large i mi).1
  refine ⟨z,h.IsFunction_of_values fz (fun i mi => (h.mem_unionSet _ _).2 ⟨P i,(h.mem_classImage cp D _).2 ⟨i,mi,rfl⟩,mz i mi⟩),mz,?_⟩
  intro i mi j mj ij
  obtain ⟨k,mk⟩ := u.nonempty (u.inter _ (large i mi).2 _ (large j mj).2)
  obtain ⟨ti,ei⟩ := (mt _ _ _).1 (h.mem_interSet.1 mk).1
  obtain ⟨tj,ej⟩ := (mt _ _ _).1 (h.mem_interSet.1 mk).2
  rw [ev _ mi,ev _ mj,← ej,← ei]
  exact comp i mi j mj k (mem_cone.1 ti).1 ij (mem_cone.1 tj).2 _ (ym _ (mem_cone.1 ti).1)

end DirectedSet
end
end Cotorsion.GBC.Wilson
