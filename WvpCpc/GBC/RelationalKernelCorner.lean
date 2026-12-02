import WvpCpc.GBC.RelationalKernelIdentities

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M}
variable (D : T.ChartAt κ) (F : L.Presheaf)
variable {z : M}
noncomputable section
local notation "k" => TwoElementRing.coefficients N
local notation "K" => F.augmentationKernel D.C

private theorem fixed_class (X : Fields M) :
    {p | D.restrictVector (X:=X) (D.identityArrow (h.first p)) (h.second p)=h.second p} ∈ classes := by
  have cu := h.classMap_first.comp h D.rep_class
  have ci := (cu.pair h (cu.pair h ((cu.comp h h.classMap_first).comp h h.classMap_identity))).comp h (BoundedGraph.Basis.ofArrow_class h)
  exact (((h.classMap_const (X 3)).apply h (ci.comp h (ContractedMonoidRing.elem_class k (D.C.monoid)))).apply h h.classMap_second).equalizer h h.classMap_second

def kernelCorner (U : M) := h.classSection (D.fixed_class K) U (K 0)

theorem kernelCorner_class : h.ClassMap (D.kernelCorner F) :=
  h.classMap_classSection (D.fixed_class K) h.classMap_id (h.classMap_const _)

theorem mem_kernelCorner {U x : M} : r x (D.kernelCorner F U) ↔
    r x (K 0) ∧ D.restrictVector (X:=K) (D.identityArrow U) x=x := by
  simp only [kernelCorner,h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]

theorem kernel_action {a x : M} (ma : r a (D.C.carrier)) (mx : r x (K 0)) :
    D.restrictVector (X:=K) a x =
      (D.arrowMap F a ma ⟨x,((mem_kernelCarrier h).1 mx).1⟩).1 :=
  (h.restrictBin_value _ (ContractedMonoidRing.elem_mem k (D.C.monoid) ma) mx).trans (D.arrowMap_value F ma ⟨x,((mem_kernelCarrier h).1 mx).1⟩).symm

theorem encode_mem_corner {U : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages))
    (v : Vector k (D.reducedBasis F z U)) : r (D.encode F k mz hu v).1 (D.kernelCorner F U) := by
  let x := D.encode F k mz hu v
  have m : r x.1 (K 0) := (mem_kernelCarrier h).2 ⟨x.2,congrArg Subtype.val (D.augmentation_encode F mz hu v)⟩
  exact (D.mem_kernelCorner F).2 ⟨m,(D.kernel_action F ((D.presentation).id_mem _ hu) m).trans
    (congrArg Subtype.val (D.encode_fixed F mz hu v))⟩

theorem encode_decode_corner {U x : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages)) (mx : r x (D.kernelCorner F U)) :
    h.value (D.fromCoordinates F k z U) (h.value (D.toCoordinates F k z U) x)=x := by
  obtain ⟨mk,fix⟩ := (D.mem_kernelCorner F).1 mx
  obtain ⟨me,aug⟩ := (mem_kernelCarrier h).1 mk
  let w : Vector k (F.basis D.C.objects) := ⟨x,me⟩
  exact congrArg Subtype.val (D.encode_decode F mz hu w
    (Subtype.ext ((D.kernel_action F ((D.presentation).id_mem _ hu) mk).symm.trans fix)) (Subtype.ext aug))

/-- The coded bijection k[B(U)] → K idᵤ and its coded inverse. -/
theorem kernelCoordinates {U : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages)) :
    let B := coefficients k (D.reducedBasis F z U)
    let A := D.kernelCorner F U
    let e := D.fromCoordinates F k z U
    let d := h.restrict (D.toCoordinates F k z U) A
    Injection h B A e ∧ Surjection h B A e ∧ IsFunction r A B d ∧
      (∀ v, r v B → h.value d (h.value e v)=v) ∧ ∀ x, r x A → h.value e (h.value d x)=x := by
  intro B A e d
  have ce := (D.fromCoordinates_spec F k z mz hu).1
  have cd := (D.toCoordinates_spec F k z U).1
  have em (x : M) (hx : r x B) : r (h.value e x) A := D.encode_mem_corner F mz hu ⟨x,hx⟩
  have dm (x : M) (hx : r x A) : r (h.value (D.toCoordinates F k z U) x) B :=
    h.value_mem cd.func ((mem_kernelCarrier h).1 ((D.mem_kernelCorner F).1 hx).1).1
  have de (x : M) (hx : r x B) : h.value d (h.value e x)=x :=
    (h.restrict_value _ (em x hx)).trans (congrArg Subtype.val (D.decode_encode F k mz hu ⟨x,hx⟩))
  have ed (x : M) (hx : r x A) : h.value e (h.value d x)=x :=
    (congrArg (h.value e) (h.restrict_value _ hx)).trans (D.encode_decode_corner F mz hu hx)
  have ef := h.IsFunction_of_values ce.func em
  have df : IsFunction r A B d := h.restrict_function dm
  exact ⟨⟨ef,fun x hx y hy eq => (de x hx).symm.trans ((congrArg (h.value d) eq).trans (de y hy))⟩,
    ⟨ef,fun x hx => ⟨_,h.value_mem df hx,ed x hx⟩⟩,df,de,ed⟩

theorem restrict_encode_corner {U V : M} (mz : r z (F.obj D.H)) (hu : r U (D.stages))
    (hv : r V (D.stages)) (uv : SubsetOf r U V) (v : Vector k (D.reducedBasis F z V)) :
    D.restrictVector (X:=K) (D.restrictionArrow U V) (h.value (D.fromCoordinates F k z V) v.1) =
      h.value (D.fromCoordinates F k z U) (h.value (D.push F k z U V) v.1) :=
  (D.kernel_action F ((D.presentation).res_mem _ hu _ hv uv)
    ((D.mem_kernelCorner F).1 (D.encode_mem_corner F mz hv v)).1).trans
    (congrArg Subtype.val (D.restrict_encode F mz hu hv uv v))

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
