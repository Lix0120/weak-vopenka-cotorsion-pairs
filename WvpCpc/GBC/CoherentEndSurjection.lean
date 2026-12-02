import WvpCpc.GBC.CoherentEndProduct

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson DirectSum
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {J X Y U : Fields M}
theorem lift_from_regular_product (ring : RingAxioms h R) (P : Product (h:=h) R (rightRegular h R) J)
    (mJ : RightModule h R J) (mY : RightModule h R Y) (mX : RightModule h R X)
    (zero : ∀ f, Linear h (R 0) J X f → ∀ x, r x (J 0) → h.value f x=X 1)
    {v f : M} (V : Linear h (R 0) Y X v) (onto : Surjection h (Y 0) (X 0) v) (F : Linear h (R 0) P.obj X f) :
    ∃ g, Linear h (R 0) P.obj Y g ∧ h.compose g v=f := by
  let A := rightRegular_module h ring
  let l := P.inl A mJ
  let j := P.inr A mJ
  have L := P.inl_linear A mJ
  have K := P.inr_linear A mJ
  have T := Linear.compose h A L F
  have Z := zero _ (Linear.compose h mJ K F)
  obtain ⟨y,my,ey⟩ := onto.onto _ (h.value_mem T.func ring.one_mem)
  obtain ⟨k,⟨kL,ek⟩,_⟩ := rightRegular_hom h ring mY my
  have comp := Linear.compose h A kL V
  have same : h.compose k v=h.compose l f := by
    apply (rightRegular_hom h ring mX (h.value_mem T.func ring.one_mem)).unique
    · exact ⟨comp,(h.compose_value kL.func ring.one_mem).trans ((congrArg (h.value v) ek).trans ey)⟩
    · exact ⟨T,rfl⟩
  have G := Linear.compose h P.module P.fst_linear kL
  refine ⟨_,G,h.function_ext (h.compose_function G.func V.func) F.func (fun u mu => ?_)⟩
  have mr := h.value_mem P.fst_linear.func mu
  have mj := h.value_mem P.snd_linear.func mu
  have ml := h.value_mem L.func mr
  have mk := h.value_mem K.func mj
  have ef : h.value f (h.value l (h.value P.fst u))=h.value f u := by
    have e := F.map_add _ ml _ mk
    rw [P.decompose A mJ mu,← h.compose_value K.func mj,Z _ mj] at e
    exact e.trans (mX.comm _ (h.value_mem F.func ml) _ mX.zero_mem) |>.trans (mX.zero_add _ (h.value_mem F.func ml)) |>.symm
  exact (h.compose_value G.func mu).trans ((congrArg (h.value v) (h.compose_value P.fst_linear.func mu)).trans
    ((h.compose_value kL.func mr).symm.trans ((congrArg (h.value · (h.value P.fst u)) same).trans ((h.compose_value L.func mr).trans ef))))

theorem lift_from_sum (N : NaturalNumbers h) (ring : RingAxioms h R) (mU : RightModule h R U) (mY : RightModule h R Y) (mX : RightModule h R X)
    {v : M} (V : Linear h (R 0) Y X v)
    (localLift : ∀ t, Linear h (R 0) U X t → ∃ s, Linear h (R 0) U Y s ∧ h.compose s v=t)
    {I f : M} (F : Linear h (R 0) (DirectSum.fields N I R U) X f) :
    ∃ g, Linear h (R 0) (DirectSum.fields N I R U) Y g ∧ h.compose g v=f := by
  let D := DirectSum.module N mU ring (I:=I)
  let H := homsOf (h:=h) R U Y
  have J {i : M} (mi : r i I) := DirectSum.inclusion_linear N ring mU mi
  let inc := DirectSum.inclusion (h:=h) I U
  have cij := DirectSum.inclusion_class (h:=h) I U
  let cm := h.classMap_compose (h.classMap_first.comp h cij) (h.classMap_const f)
  let cs := h.classMap_compose h.classMap_second (h.classMap_const v)
  obtain ⟨_,k,ff,ev⟩ := h.equation_table (h.classMap_const H) cs cm I (fun i mi => by
    obtain ⟨s,S,e⟩ := localLift _ (Linear.compose h mU (J mi) F)
    exact ⟨s,mem_homs.2 S,by simpa only [h.first_pair,h.second_pair,Function.comp_apply] using e⟩)
  have K (i : M) (mi : r i I) : Linear h (R 0) U Y (h.value k i) ∧ h.compose (h.value k i) v=h.compose (inc i) f := by
    obtain ⟨p,e⟩ := ev i mi
    exact ⟨mem_homs.1 p,by simpa only [h.first_pair,h.second_pair,Function.comp_apply] using e⟩
  let G := liftMap N mY I k U
  have LG := liftMap_linear N ring mU mY (fun i mi => (K i mi).1)
  refine ⟨G,LG,?_⟩
  let fam := h.table _ (h.classMap_compose (h.classMap_second.comp h cij) (h.classMap_const f)) h.emptySet I
  have ef {i : M} (mi : r i I) : h.value fam i=h.compose (inc i) f := by
    simp only [fam,h.table_val _ _ _ _ mi,Function.comp_apply,h.second_pair,inc]
  have hf : IsFunction r I (homsOf (h:=h) R U X) fam := by
    obtain ⟨_,T,_⟩ := h.table_function (h.classMap_compose (h.classMap_second.comp h cij) (h.classMap_const f)) h.emptySet I
    exact h.IsFunction_of_values T (fun i mi => (ef mi).symm ▸ mem_homs.2 (Linear.compose h mU (J mi) F))
  apply (DirectSum.existsUnique_lift N ring mU mX hf).unique
  · refine ⟨Linear.compose h D LG V,fun i mi => ?_⟩
    rw [ef mi,← Model.compose_assoc_values (J mi).func LG.func V.func]
    have e : h.compose (inc i) G=h.value k i := by
      apply h.function_ext (h.compose_function (J mi).func LG.func) (K i mi).1.func
      intro x mx
      exact (h.compose_value (J mi).func mx).trans ((congrArg (h.value G) (inclusion_value mx)).trans (liftMap_single N mU mY (fun i mi => (K i mi).1) mi mx))
    exact (congrArg (h.compose · v) e).trans (K i mi).2
  · exact ⟨F,fun _ mi => (ef mi).symm⟩

theorem post_surjective (N : NaturalNumbers h) (ring : RingAxioms h R) (P : Product (h:=h) R (rightRegular h R) J)
    (mJ : RightModule h R J) (mY : RightModule h R Y) (mX : RightModule h R X)
    (zero : ∀ f, Linear h (R 0) J X f → ∀ x, r x (J 0) → h.value f x=X 1)
    {v : M} (V : Linear h (R 0) Y X v) (onto : Surjection h (Y 0) (X 0) v) (I : M) :
    let G := DirectSum.fields N I R P.obj
    Surjection h (phi (h:=h) R G Y 0) (phi (h:=h) R G X 0) (post (h:=h) R G Y v) := by
  let G := DirectSum.fields N I R P.obj
  have mG := DirectSum.module N P.module ring (I:=I)
  refine ⟨(post_linear mG mY mX V).func,fun f mf => ?_⟩
  obtain ⟨g,lg,eg⟩ := lift_from_sum N ring P.module mY mX V (fun t lt => lift_from_regular_product ring P mJ mY mX zero V onto lt) (mem_homs.1 mf)
  exact ⟨g,mem_homs.2 lg,(post_value lg).trans eg⟩

end
end Cotorsion.GBC.InternalModule.CoherentEnd
