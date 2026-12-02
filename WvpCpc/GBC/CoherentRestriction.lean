import WvpCpc.GBC.CornerMaps
import WvpCpc.GBC.PresheafKernels

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InverseSystem.Material InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical
variable (N : NaturalNumbers h) {I S : M}
local notation "k" => TwoElementRing.coefficients N

def terminalKey {C : M} (mc : r C S) : Point (r:=r) ((terminal h).basis S) :=
  ⟨h.opair C h.emptySet,(terminal h).mem_basis.2 ⟨C,mc,_,h.mem_upair.2 (Or.inl rfl),rfl⟩⟩

private def coordinateMap (K : Coefficients h) {A B : M} (i : Point (r:=r) A) (v : Vector K B) : Map K A B where
  toFun x := coeff K x i • v
  map_add' _ _ := by simp only [coeff_add,add_smul]
  map_smul' _ _ := by simp only [coeff_smul,mul_smul,RingHom.id_apply]

private theorem coordinateMap_coded (K : Coefficients h) {A B : M} (i : Point (r:=r) A) (v : Vector K B) :
    Coded K (coordinateMap K i v) := Coded.of_class K _
      (((h.classMap_const (FreeModule.smul K B)).apply h (h.classMap_id.apply h (h.classMap_const i.1))).apply h (h.classMap_const v.1))
      (fun _ => rfl)

theorem injectiveArrow_tag {C D a : M} (sub : SubsetOf r S (objects h I)) (mc : r C S) (md : r D S)
    (ma : r a (graphInjections h C D)) : r (tag h C D a) (injectiveArrows h I S) :=
  (mem_injectiveArrows h).2 ⟨(tag_mem h).2 ⟨sub _ mc,sub _ md,((mem_graphInjections h).1 ma).1⟩,
    by simpa only [source_tag] using mc,by simpa only [target_tag] using md,
    by simpa only [arrow_tag,source_tag,target_tag] using ma⟩

theorem restrict_to_singleton (F : Presheaf h) (sub : SubsetOf r S (objects h I)) {O C a : M}
    (mo : r O S) (mc : r C S) (ma : r a (graphInjections h O C)) {z : M} (mz : r z (F.obj O))
    (unique : ∀ y, r y (F.obj O) → y=z) (v : Vector k (F.basis S)) :
    (linearization N F I S).B.op (injectiveGenerator N _ (injectiveArrow_tag sub mo mc ma)) v =
    coeff k (Charts.augmentationMap F N sub v) (terminalKey mc) • Charts.keyVector F N mo mz := by
  let E := linearization N F I S
  let g := injectiveGenerator N _ (injectiveArrow_tag sub mo mc ma)
  let A := Charts.augmentationMap F N sub
  let i := terminalKey (h:=h) mc
  let w := Charts.keyVector F N mo mz
  have eq : E.B.op g = (coordinateMap k i w).comp A := by
    apply (E.B.right g).ext k ((coordinateMap_coded k i w).comp k (Charts.augmentationMap_coded F N sub))
    intro j
    obtain ⟨D,md,y,my,d⟩ := F.mem_basis.1 j.2
    have je : j=(⟨h.opair D y,F.mem_basis.2 ⟨_,md,_,my,rfl⟩⟩ : Point (r:=r) (F.basis S)) := Subtype.ext d.symm
    rw [je]
    change E.B.op g (Charts.keyVector F N md my) =
      coeff k (Charts.augmentationMap F N sub (Charts.keyVector F N md my)) i • w
    rw [Charts.augmentationMap_basis]
    change E.B.op g (Charts.keyVector F N md my) = coeff k (basisVector k (terminalKey md)) i • w
    rw [coeff_basis]
    let b := Basis.ofArrow h (tag h O C a)
    have mb : r b (injectiveCarrier h I S) := (mem_injectiveCarrier h).2 (Or.inr ((mem_injectiveBasis h).2
      (Or.inr ⟨_,injectiveArrow_tag sub mo mc ma,rfl⟩)))
    have act := Charts.arrowMap_generator F N mb md my
    change (E.B.op g (Charts.keyVector F N md my)).1 = (F.pointed I S).elem k
      (F.act (Basis.ofArrow h (tag h O C a)) (h.opair D y)) at act
    simp only [F.act_arrow,target_tag,source_tag,arrow_tag] at act
    by_cases e : C=D
    · subst D
      have yi := F.mem ((mem_objects h).1 (sub _ mo)).2 ((mem_objects h).1 (sub _ mc)).2 ma my
      rw [if_pos rfl,unique _ yi] at act
      rw [if_pos rfl,one_smul]
      exact Subtype.ext (act.trans (if_neg ((F.nonzero (S:=S)).1 (F.mem_basis.2 ⟨_,mo,_,mz,rfl⟩)).2))
    · have ne : terminalKey (h:=h) md ≠ i := fun s => e (h.opair_inj (show h.opair D h.emptySet = h.opair C h.emptySet from congrArg Subtype.val s)).1.symm
      rw [if_neg ne,zero_smul]
      rw [if_neg e] at act
      exact Subtype.ext (act.trans (if_pos rfl))
  exact LinearMap.congr_fun eq v

theorem terminal_augmentation (sub : SubsetOf r S (objects h I)) :
    Charts.augmentationMap (terminal h) N sub=LinearMap.id := by
  apply (Charts.augmentationMap_coded (terminal h) N sub).ext k (coded_id k _)
  intro i
  obtain ⟨C,mc,x,mx,e⟩ := (terminal h).mem_basis.1 i.2
  obtain rfl : x=h.emptySet := or_self_iff.1 (h.mem_upair.1 mx)
  have ie : i=terminalKey (h:=h) mc := Subtype.ext e.symm
  rw [ie]
  exact Charts.augmentationMap_basis (terminal h) N sub mc mx

/-- Restriction along the arrow from the empty graph to C gives the coefficient at C in k̲. -/
theorem terminal_restriction (sub : SubsetOf r S (objects h I)) {O C a : M} (mo : r O S) (mc : r C S)
    (ma : r a (graphInjections h O C)) (v : Vector k ((terminal h).basis S)) :
    coeff k ((linearization N (terminal h) I S).B.op (injectiveGenerator N _ (injectiveArrow_tag sub mo mc ma)) v)
      (terminalKey mo) = coeff k v (terminalKey mc) := by
  have m : r h.emptySet ((terminal h).obj O) := h.mem_upair.2 (Or.inl rfl)
  rw [restrict_to_singleton N (terminal h) sub mo mc ma m (fun _ mx => or_self_iff.1 (h.mem_upair.1 mx)),terminal_augmentation]
  change coeff k (coeff k v (terminalKey mc) • basisVector k (terminalKey mo)) (terminalKey mo) = _
  simp only [coeff_smul,coeff_basis,ite_true,mul_one]

end
end Cotorsion.GBC.BoundedGraph.Presheaf
