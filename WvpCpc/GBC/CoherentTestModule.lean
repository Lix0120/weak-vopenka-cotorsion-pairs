import WvpCpc.GBC.RightCoherent
import WvpCpc.GBC.CoherentEndResolution
import WvpCpc.GBC.CoherentEndRankOne
import WvpCpc.GBC.CoherentRepresentable

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A copy of the right regular module in (R ⊕ J)^(I). -/
theorem regular_summand (N : NaturalNumbers h) {R : RingFields M} {J : Fields M}
    (ringR : RingAxioms h R) (mJ : RightModule h R J) (P : Product (h:=h) R (rightRegular h R) J)
    {I i : M} (mi : r i I) :
    let G := fields N I R P.obj
    Nonempty (FreeSummand h R G) := by
  have reg := rightRegular_module h ringR
  have L := P.inl_linear reg mJ
  have A := inclusion_linear N ringR P.module mi
  have B := projection_linear N ringR P.module mi
  have inc := Linear.compose h reg L A
  have proj := Linear.compose h (module N P.module ringR) B P.fst_linear
  refine ⟨⟨_,_,inc,proj,h.function_ext (h.compose_function inc.func proj.func) (h.identity_function _) (fun s ms => ?_)⟩⟩
  have x := h.value_mem L.func ms
  have v := h.value_mem A.func x
  calc
    _ = h.value (h.compose (projection N I P.obj i) P.fst) (h.value (h.compose (P.inl reg mJ) (inclusion (h:=h) I P.obj i)) s) := h.compose_value inc.func ms
    _ = h.value P.fst (h.value (projection N I P.obj i) (h.value (inclusion (h:=h) I P.obj i) (h.value (P.inl reg mJ) s))) := by
      rw [h.compose_value L.func ms,h.compose_value B.func v]
    _ = h.value P.fst (h.value (P.inl reg mJ) s) := congrArg (h.value P.fst)
      ((projection_value N v).trans ((congrArg (h.value · i) (inclusion_value x)).trans ((single_value _ mi).trans (if_pos rfl))))
    _ = _ := (P.inl_values reg mJ ms).1.trans (h.identity_value ms).symm

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule InternalModule.CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Over the graph ring of §2, the module G gives the right coherent ring and
the cyclic module with the resolution of Corollary A.1. -/
theorem coherent_test_module (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I))
    (base : r (completeGraph h I) S)
    (reps : ∀ H, IsGraph r H → (∃ f, Injection h (h.first H) I f) → ∃! C, r C S ∧ Isomorphic h H C) :
    let R := (twoElementAlgebra N I S).fields
    let k := (linearization N (terminal h) I S).fields
    ∃ G : Fields M, RightModule h R G ∧
      let T := ring (h:=h) R G
      let Y := phi (h:=h) R G k
      RightCoherent N T ∧
      (∃ x, r x (Y 0) ∧ ∀ y, r y (Y 0) → ∃ s, r s (T 0) ∧ h.bin (Y 3) s x=y) ∧
      (∃ l q, ExactSequence h (T 0) (rightRegular h T) (rightRegular h T) Y l q) ∧
      Nonempty (FreeSummand h R G) ∧
      ∀ {E : Fields M}, RightModule h R E → ∀ {v}, Linear h (R 0) E k v → Surjection h (E 0) (k 0) v →
        Surjection h (phi (h:=h) R G E 0) (Y 0) (post (h:=h) R G E v) := by
  let R := (twoElementAlgebra N I S).fields
  let k := (linearization N (terminal h) I S).fields
  let F := injections (h:=h) _ (isGraph_completeGraph h I)
  have ringR := twoElementAlgebra_ring N I S
  have mk := rightModule N (terminal h) I S
  obtain ⟨⟨i,p,inc,proj,split⟩,mJ,E,zero⟩ := completeGraph_augmentation N sub base reps
  obtain ⟨P⟩ := product_exists ringR (rightRegular_module h ringR) mJ
  obtain ⟨κ,ok,inf,small⟩ := DirectSum.exists_exponent N P.obj
  obtain ⟨t,inj⟩ := DirectSum.naturals_le_index N inf
  let G := DirectSum.fields N (h.powerSet κ) R P.obj
  have mG := DirectSum.module N P.module ringR (I:=h.powerSet κ)
  have ringT := ring_axioms mG
  obtain ⟨l,q,seq⟩ := resolution_of_summand N ringR mJ (rightModule N F I S) mk P E inc proj split zero inj
  have onto {V : Fields M} (mV : RightModule h R V) {v : M} (Vlin : Linear h (R 0) V k v) (sur : Surjection h (V 0) (k 0) v) :=
    post_surjective N ringR P mJ mV mk zero Vlin sur (h.powerSet κ)
  exact ⟨G,mG,DirectSum.end_rightCoherent N ringR P.module ok inf small,cyclic_of_resolution ringT seq,⟨l,q,seq⟩,
    DirectSum.regular_summand N ringR mJ P (h.value_mem inj.func N.zero),fun {_} mE {_} lin sur => onto mE lin sur⟩

end
end Cotorsion.GBC.BoundedGraph.Presheaf
