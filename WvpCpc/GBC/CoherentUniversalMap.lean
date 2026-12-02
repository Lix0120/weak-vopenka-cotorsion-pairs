import WvpCpc.GBC.CoherentSumCardinality
import WvpCpc.GBC.CoherentEndSurjection

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The map G → K through which every map G → K factors by an endomorphism of G. -/
theorem universal_map (N : NaturalNumbers h) {R : RingFields M} {U K : Fields M}
    (ring : RingAxioms h R) (mU : RightModule h R U) (mK : RightModule h R K) {I : M}
    (size : CardLE h (homsOf (h:=h) R U K) I) :
    let G := fields N I R U
    ∃ q, Linear h (R 0) G K q ∧ ∀ f, Linear h (R 0) G K f →
      ∃ s, Linear h (R 0) G G s ∧ h.compose s q=f := by
  let H := homsOf (h:=h) R U K
  obtain ⟨j,inj⟩ := size
  have ne : ∃ x, r x H := ⟨_,mem_homs.2 (zero_linear h mU mK)⟩
  obtain ⟨g,cg,mem,back⟩ := ModelOps.left_inverse h ((h.classMap_const j).apply h h.classMap_id) ne inj.inj
  obtain ⟨_,t,ft,ev,_⟩ := cg.onSet h I
  have ff : IsFunction r I H t := h.IsFunction_of_values ft (fun i mi => (ev i mi).symm ▸ mem i)
  obtain ⟨q,⟨lin,on_i⟩,_⟩ := existsUnique_lift N ring mU mK ff
  refine ⟨q,lin,fun _ F => lift_from_sum N ring mU (module N mU ring) mK lin (fun a A => ?_) F⟩
  have ma : r a H := mem_homs.2 A
  have mi := h.value_mem inj.func ma
  exact ⟨inclusion (h:=h) I U (h.value j a),inclusion_linear N ring mU mi,
    (on_i _ mi).trans ((ev _ mi).trans (back _ ma))⟩

/-- The universal map for each submodule K of a finite power of the large sum in Corollary A.1. -/
theorem universal_map_of_finite_power (N : NaturalNumbers h) {R : RingFields M} {U K : Fields M}
    (ring : RingAxioms h R) (mU : RightModule h R U) (mK : RightModule h R K) {κ n : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (small : CardLE h (U 0) κ) (mn : r n N.set)
    (sub : SubsetOf r (K 0) (h.functions n (carrier N (h.powerSet κ) U))) :
    let G := fields N (h.powerSet κ) R U
    ∃ q, Linear h (R 0) G K q ∧ ∀ f, Linear h (R 0) G K f → ∃ s, Linear h (R 0) G G s ∧ h.compose s q=f :=
  universal_map N ring mU mK (hom_count N R U K ok inf small mn sub)

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
