import WvpCpc.GBC.PIDUncountable
import WvpCpc.GBC.ColoringBounds

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

/-- On a set orthogonal to the P-ideal, only finitely many colors occur below E. -/
theorem bounded_orthogonal {D c Z E : M} (fc : IsFunction r (h.product D D) N.set c) (dir : Directed (r:=r) D)
    (tri : ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k → Triangle (h:=h) c i j k)
    (zd : SubsetOf r Z D) (orth : ∀ a, SubsetOf r a Z → r a (traceIdeal N D c) → N.IsFinite a) (me : r E D) :
    ∃ n, r n N.set ∧ ∀ x, r x Z → SubsetOf r x E → SubsetOf r (color (h:=h) c x E) n := by
  obtain ⟨K,mK⟩ := h.separation _ (h.subset_class h.classMap_id (h.classMap_const E)) Z
  have mk' {x : M} : r x K ↔ r x Z ∧ SubsetOf r x E := mK x
  let v (x : M) := color (h:=h) c x E
  let cv : h.ClassMap v := (h.classMap_const c).apply h (h.classMap_id.pair h (h.classMap_const E))
  let T := h.classImage cv K
  obtain ⟨s,cs,pick⟩ := ModelOps.partial_inverse h cv K
  have chosen {i : M} (mi : r i T) : r (s i) K ∧ v (s i)=i := pick i ((h.mem_classImage cv _ _).1 mi)
  have tn : SubsetOf r T N.set := fun i mi => (chosen mi).2 ▸ h.value_mem fc (h.pair_mem_product.2 ⟨zd _ (mk'.1 (chosen mi).1).1,me⟩)
  let a := h.classImage cs T
  have ak : SubsetOf r a K := fun _ mx => by obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cs _ _).1 mx; exact (chosen mi).1
  have az : SubsetOf r a Z := fun x mx => (mk'.1 (ak x mx)).1
  have cnt := (CardLE.image_le (X:=T) cs).trans (CardLE.of_subset tn)
  have mem := (traceIdeal_at_bound N fc dir tri (fun x mx => zd x (az x mx)) cnt me (fun x mx => (mk'.1 (ak x mx)).2)).2 (by
    intro n mn
    apply ((N.finite_nat (N.succ mn)).of_cardLE N (CardLE.image_le cs)).subset N
    intro x mx
    obtain ⟨mx,row⟩ := h.mem_interSet.1 mx
    obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cs _ _).1 mx
    have le : SubsetOf r i n := (chosen mi).2 ▸ (mem_colorRow.1 row).2.2
    have lt := (h.ordinal_subset (Model.ordinal_mem N.ordinal (tn i mi)) (Model.ordinal_mem N.ordinal mn)).1 le
    exact (h.mem_classImage cs _ _).2 ⟨i,(h.mem_successor _ _).2 lt.symm,rfl⟩)
  have sm := orth a az mem
  obtain ⟨n,mn,bound⟩ := (sm.of_cardLE N (CardLE.image_le cv)).bound N (fun _ m => by
    obtain ⟨x,mx,rfl⟩ := (h.mem_classImage cv _ _).1 m
    exact h.value_mem fc (h.pair_mem_product.2 ⟨zd _ (az _ mx),me⟩))
  refine ⟨n,mn,fun x mx xe => ?_⟩
  have vT : r (v x) T := (h.mem_classImage cv _ _).2 ⟨x,mk'.2 ⟨mx,xe⟩,rfl⟩
  have less := bound _ ((h.mem_classImage cv _ _).2 ⟨_,(h.mem_classImage cs _ _).2 ⟨_,vT,rfl⟩,(chosen vT).2⟩)
  exact (Model.ordinal_mem N.ordinal mn).1 _ less

/-- A countable material cover of a countably directed set has a cofinal member. -/
theorem cofinal_member_of_cover {D I : M} (cnt : CardLE h I N.set)
    (upper : ∀ a, SubsetOf r a D → CardLE h a N.set → ∃ E, r E D ∧ ∀ x, r x a → SubsetOf r x E)
    (H : M → M) (cH : h.ClassMap H) (sub : ∀ i, r i I → SubsetOf r (H i) D)
    (cover : ∀ x, r x D → ∃ i, r i I ∧ r x (H i)) : ∃ i, r i I ∧ Cofinal (r:=r) D (H i) := by
  by_contra! neg
  let C := {p | r (h.second p) D ∧ ∀ y, r y (H (h.first p)) → ¬SubsetOf r (h.second p) y}
  have cC : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    (h.all_mem_class (h.classMap_first.comp h cH) (h.class_neg (h.subset_class (h.classMap_first.comp h h.classMap_second) h.classMap_second)))
  obtain ⟨f,cf,pick⟩ := h.choiceMap cC
  have rel (i x : M) : Rel r C i x ↔ r x D ∧ ∀ y, r y (H i) → ¬SubsetOf r x y := by simp [C,h.rel_iff]
  have bad {i : M} (mi : r i I) : r (f i) D ∧ ∀ y, r y (H i) → ¬SubsetOf r (f i) y := by
    apply (rel _ _).1 (pick i ?_)
    have no := neg i mi
    unfold Cofinal at no
    by_contra! missing
    exact no ⟨sub i mi,fun x mx => by
      by_contra! absent
      exact missing x ((rel i x).2 ⟨mx,absent⟩)⟩
  obtain ⟨E,me,bnd⟩ := upper (h.classImage cf I) (fun x mx => by
    obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cf _ _).1 mx
    exact (bad mi).1) ((CardLE.image_le cf).trans cnt)
  obtain ⟨i,mi,hit⟩ := cover E me
  exact (bad mi).2 E hit (bnd _ ((h.mem_classImage cf _ _).2 ⟨i,mi,rfl⟩))

/-- PID gives a cofinal set with bounded colors. -/
theorem bounded_of_pid {D : M} (pid : PID N D)
    (upper : ∀ a, SubsetOf r a D → CardLE h a N.omegaOne → ∃ E, r E D ∧ ∀ x, r x a → SubsetOf r x E)
    (dir : Directed (r:=r) D) : BoundedSubadditive N D := by
  intro c fc _ tri
  have uc (a : M) (s : SubsetOf r a D) (ca : CardLE h a N.set) := upper a s (ca.trans (CardLE.of_subset N.omega_subset_omegaOne))
  rcases pid _ (traceIdeal_pIdeal N fc dir tri uc) with ⟨Y,sy,large,small⟩|⟨f,ff,cov,orth⟩
  · exact (large (countable_of_trace_homogeneous N fc upper sy small)).elim
  let Z := h.value f
  let F := {v | r (h.second v) (Z (h.first (h.first v))) ∧
    ∀ x, r x (Z (h.first (h.first v))) → SubsetOf r x (h.second v) →
      SubsetOf r (color (h:=h) c x (h.second v)) (h.second (h.first v))}
  let cZ := (h.classMap_const f).apply h (h.classMap_first.comp h h.classMap_first)
  have cF : F ∈ classes := by
    apply h.class_conj (h.classMap_second.membership h cZ)
    apply h.all_mem_class cZ
    let E := h.classMap_first.comp h h.classMap_second
    apply h.implication_class (h.subset_class h.classMap_second E)
    exact h.subset_class ((h.classMap_const c).apply h (h.classMap_second.pair h E))
      ((h.classMap_first.comp h h.classMap_first).comp h h.classMap_second)
  let H (p : M) := h.classSection cF p D
  have cH : h.ClassMap H := h.classMap_classSection cF h.classMap_id (h.classMap_const D)
  have mem {p y : M} : r y (H p) ↔ r y D ∧ r y (Z (h.first p)) ∧ ∀ x, r x (Z (h.first p)) →
      SubsetOf r x y → SubsetOf r (color (h:=h) c x y) (h.second p) := by
    simp only [H,h.mem_classSection,F,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  obtain ⟨p,mp,cof⟩ := cofinal_member_of_cover N (ModelOps.square_injection h N N.ordinal (fun _ m => m)) uc H cH
    (fun _ _ _ m => (mem.1 m).1) (fun E me => by
      obtain ⟨i,mi,zi⟩ := cov E me
      obtain ⟨n,mn,bnd⟩ := bounded_orthogonal N fc dir tri ((h.mem_powerSet _ _).1 (h.value_mem ff mi)) (orth i mi) me
      exact ⟨h.opair i n,h.pair_mem_product.2 ⟨mi,mn⟩,mem.2 (by simpa only [h.first_pair,h.second_pair] using And.intro me (And.intro zi bnd))⟩)
  obtain ⟨i,_,n,mn,rfl⟩ := h.mem_product.1 mp
  refine ⟨H (h.opair i n),cof,n,mn,fun x mx y my xy => ?_⟩
  simpa only [h.second_pair] using (mem.1 my).2.2 x (mem.1 mx).2.1 xy

theorem bounded_subsetsLE_of_pid {κ X : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.omegaOne κ)
    (pid : PID N (BoundedGraph.subsetsLE h κ X)) : BoundedSubadditive N (BoundedGraph.subsetsLE h κ X) := by
  have omega : SubsetOf r N.set κ := fun x mx => inf x (N.omega_subset_omegaOne x mx)
  exact bounded_of_pid N pid (fun _ sub cnt => BoundedGraph.upper_subsetsLE N ok omega sub (cnt.trans (CardLE.of_subset inf)))
    (BoundedGraph.directed_subsetsLE N ok omega)

end
end Cotorsion.GBC.Wilson.DirectedSet
