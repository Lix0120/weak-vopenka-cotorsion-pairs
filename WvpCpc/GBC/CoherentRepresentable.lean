import WvpCpc.GBC.CoherentKernel
import WvpCpc.GBC.CoherentSummand

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InverseSystem.Material InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

private def arrowCode (H x : M) := if x=h.emptySet then Basis.zero h else Basis.ofArrow h (tag h (h.first x) H (h.second x))

private theorem arrowCode_class (H : M) : h.ClassMap (arrowCode (h:=h) H) :=
  Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const h.emptySet)) (h.classMap_const _)
    ((h.classMap_first.pair h ((h.classMap_const H).pair h h.classMap_second)).comp h (Basis.ofArrow_class h))

private theorem arrowCode_key (H C f : M) : arrowCode (h:=h) H (h.opair C f) = Basis.ofArrow h (tag h C H f) := by
  have ne : h.opair C f≠h.emptySet := by
    intro eq
    exact h.not_mem_empty _ (eq ▸ (show r (h.upair C C) (h.opair C f) from h.mem_upair.2 (Or.inl rfl)))
  simp only [arrowCode,if_neg ne,h.first_pair,h.second_pair]

variable {I S H : M} (gH : IsGraph r H)
local notation "F" => injections (h:=h) H gH

private theorem arrowCode_mem (sub : SubsetOf r S (objects h I)) (mh : r H S) {x : M} (mx : r x ((F).carrier S)) :
    r (arrowCode (h:=h) H x) (injectiveCarrier h I S) := by
  rcases (F).mem_carrier.1 mx with rfl|mb
  · exact (mem_injectiveCarrier h).2 (Or.inl (if_pos rfl))
  obtain ⟨C,mc,f,mf,rfl⟩ := (F).mem_basis.1 mb
  rw [arrowCode_key]
  exact (mem_injectiveCarrier h).2 (Or.inr ((mem_injectiveBasis h).2 (Or.inr ⟨_,injectiveArrow_tag sub mc mh mf,rfl⟩)))

private theorem arrowCode_equivariant {a x : M} (ma : r a (injectiveCarrier h I S)) (mx : r x ((F).carrier S)) :
    arrowCode (h:=h) H ((F).act a x)=Basis.mul h (arrowCode (h:=h) H x) a := by
  have ez : arrowCode (h:=h) H h.emptySet=Basis.zero h := if_pos rfl
  rcases (F).mem_carrier.1 mx with rfl|mb
  · simp only [act_zero,ez,Basis.zero_mul]
  obtain ⟨C,_,f,_,rfl⟩ := (F).mem_basis.1 mb
  rcases (mem_injectiveCarrier h).1 ma with rfl|mb
  · simp only [zero_act,ez,Basis.mul_zero]
  rcases (mem_injectiveBasis h).1 mb with rfl|⟨b,_,rfl⟩
  · simp only [act_one,Basis.mul_one]
  simp only [(F).act_arrow,arrowCode_key,Basis.mul_arrows,source_tag]
  split_ifs with e
  · simp only [arrowCode_key,BoundedGraph.comp,target_tag,arrow_tag,injections]
  · exact ez

private theorem arrowCode_orbit {x : M} (mx : r x ((F).carrier S)) :
    (F).act (arrowCode (h:=h) H x) (h.opair H (h.identity (h.first H)))=x := by
  rcases (F).mem_carrier.1 mx with rfl|mb
  · change (F).act (if h.emptySet=h.emptySet then _ else _) _=_
    rw [if_pos rfl,(F).zero_act]
  obtain ⟨C,_,f,mf,rfl⟩ := (F).mem_basis.1 mb
  rw [arrowCode_key,(F).act_arrow,target_tag,if_pos rfl,source_tag,arrow_tag]
  apply congrArg (h.opair C)
  have ff := ((mem_graphInjections h).1 mf).2.func
  exact h.function_ext (h.compose_function ff (h.identity_function _)) ff (fun x hx =>
    (h.compose_value ff hx).trans (h.identity_value (h.value_mem ff hx)))

/-- The module on injections into H is a summand of the right regular module. -/
theorem representable_summand (N : NaturalNumbers h) (sub : SubsetOf r S (objects h I)) (mh : r H S) :
    let R := (twoElementAlgebra N I S).fields
    let X := (linearization N F I S).fields
    ∃ i p, Linear h (R 0) X (rightRegular h R) i ∧ Linear h (R 0) (rightRegular h R) X p ∧ h.compose i p=h.identity (X 0) := by
  let gen := h.opair H (h.identity (h.first H))
  have mg : r gen ((F).carrier S) := (F).mem_carrier.2 (Or.inr ((F).mem_basis.2 ⟨_,mh,_,graphInjection_id h gH,rfl⟩))
  exact (linearization N F I S).summand_of_cyclic (twoElementAlgebra N I S) mg (arrowCode_class (h:=h) H)
    (fun _ => arrowCode_mem gH sub mh) (if_pos rfl) (fun _ ma _ mx => arrowCode_equivariant gH ma mx)
    (fun _ mx => arrowCode_orbit gH mx)

/-- The augmentation u₀ and its kernel in Corollary A.1. -/
theorem completeGraph_augmentation (N : NaturalNumbers h) (sub : SubsetOf r S (objects h I)) (mh : r (completeGraph h I) S)
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃! C, r C S ∧ Isomorphic h G C) :
    let R := (twoElementAlgebra N I S).fields
    let F₀ := injections (h:=h) _ (isGraph_completeGraph h I)
    let X := (linearization N F₀ I S).fields
    let Y := (linearization N (terminal h) I S).fields
    let J := augmentationKernel N I S F₀
    let ε := (augmentation F₀).moduleMap N S
    (∃ i p, Linear h (R 0) X (rightRegular h R) i ∧ Linear h (R 0) (rightRegular h R) X p ∧ h.compose i p=h.identity (X 0)) ∧
    RightModule h R J ∧ ExactSequence h (R 0) J X Y (h.identity (J 0)) ε ∧
    ∀ f, Linear h (R 0) J Y f → ∀ x, r x (J 0) → h.value f x=Y 1 := by
  dsimp only
  let F₀ := injections (h:=h) _ (isGraph_completeGraph h I)
  have mX := rightModule N F₀ I S
  have mY := rightModule N (terminal h) I S
  have ε := (augmentation F₀).moduleMap_linear N sub
  refine ⟨representable_summand (isGraph_completeGraph h I) N sub mh,kernel_module h (twoElementAlgebra_ring N I S) mX mY ε,
    kernel_exact h mX mY ε (augmentation_onto N sub F₀ ?_),fun _ => representable_hom_zero N sub reps (isGraph_completeGraph h I)⟩
  intro C mc
  exact ⟨_,graphInjection_completeGraph h ((mem_objects h).1 (sub C mc)).2 (vertices h (sub C mc))⟩

end
end Cotorsion.GBC.BoundedGraph.Presheaf
