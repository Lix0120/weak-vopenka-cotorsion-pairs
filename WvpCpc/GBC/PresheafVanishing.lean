import WvpCpc.GBC.SupportSections
import WvpCpc.GBC.SubgraphTails
import WvpCpc.GBC.PresheafKernels
import WvpCpc.GBC.PresheafGluing

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h := h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)

include sub in
/-- Vanishing in the augmentation kernel when every compatible family has at most
one generator in each support on a tail. -/
theorem hom_kernel_zero_of_support (N : NaturalNumbers h) (F : Presheaf h) {p : M}
    (ip : Injection h (h.product N.set I) I p)
    (single : ∀ z, D.Compatible N F z → ∃ B, r B (smallSubsets h H I) ∧ ∀ U, Tail (h := h) H I B U →
      let T := support (TwoElementRing.coefficients N) (F.basis S) (h.value z U)
      ∀ x, r x T → ∀ y, r y T → x = y)
    {f : M} (lin : Linear h ((twoElementAlgebra N I S).fields 0)
      (Presheaf.linearization N (Presheaf.injections H gH) I S).fields (Presheaf.augmentationKernel N I S F) f) :
    ∀ x, r x ((Presheaf.linearization N (Presheaf.injections H gH) I S).fields 0) →
      h.value f x = (Presheaf.augmentationKernel N I S F) 1 := by
  let k := TwoElementRing.coefficients N
  let G := Presheaf.injections (h := h) H gH
  let L := Presheaf.linearization N G I S
  let E := Presheaf.linearization N F I S
  let V := Presheaf.linearization N (Presheaf.terminal h) I S
  let K := Presheaf.augmentationKernel N I S F
  let ε := (Presheaf.augmentation F).moduleMap N S
  let R := (twoElementAlgebra N I S).fields
  have lL := Presheaf.rightModule N G I S
  have lE := Presheaf.rightModule N F I S
  have lV := Presheaf.rightModule N (Presheaf.terminal h) I S
  have inc := (kernel_closed h lE lV ((Presheaf.augmentation F).moduleMap_linear N sub)).inclusion
  let g := h.compose f (h.identity (K 0))
  have lg : Linear h (R 0) L.fields E.fields g := lin.compose h lL inc
  have eg (x : M) (hx : r x (L.fields 0)) : h.value g x = h.value f x :=
    (h.compose_value lin.func hx).trans (h.identity_value (h.value_mem lin.func hx))
  obtain ⟨Z,e,cZ,j,_,ev⟩ := D.evaluation sub gH N F
  let z := h.value e g
  have comp : D.Compatible N F z := (cZ _).1 (h.value_mem j.func (mem_homs.2 lg))
  let basisU (U : M) := FreeModule.basis k (G.basis S) (D.inclusionKey U)
  have bm (U : M) (hu : r U (smallSubsets h H I)) : r (basisU U) (L.fields 0) :=
    basis_mem k (D.inclusionKey_mem sub gH hu)
  have aug (U : M) (hu : r U (smallSubsets h H I)) : h.value ε (h.value z U) = V.fields 1 := by
    have eq : h.value z U = h.value f (basisU U) := (ev g lg U hu).trans (eg _ (bm U hu))
    rw [eq]
    exact ((mem_kernelCarrier h).1 (h.value_mem lin.func (bm U hu))).2
  obtain ⟨B,hB,small⟩ := single z comp
  have van (U : M) (hu : Tail (h := h) H I B U) : h.value z U = E.fields 1 :=
    congrArg Subtype.val (eq_zero_of_subsingleton_support k ((Presheaf.augmentation F).basisMap_function sub)
      ⟨_,h.value_mem comp.1 hu.1⟩ (small U hu) (aug U hu.1))
  have all_zero (U : M) (hu : r U (smallSubsets h H I)) : h.value z U = E.fields 1 := by
    let W := h.unionPair B U
    have hw := unionPair_small N ip hB hu
    have uw : SubsetOf r U W := fun _ m => h.mem_unionPair.2 (Or.inr m)
    have bw : SubsetOf r B W := fun _ m => h.mem_unionPair.2 (Or.inl m)
    have eq := (comp.2.2 U hu W hw uw).symm
    rw [van W ⟨hw,bw⟩] at eq
    exact eq.trans (E.actValue_null k ((D.stage_presentation sub gH).res_mem U hu W hw uw))
  let g₀ := constantMap h (L.fields 0) (E.fields 1)
  have l₀ : Linear h (R 0) L.fields E.fields g₀ := zero_linear h lL lE
  have c₀ := (cZ _).1 (h.value_mem j.func (mem_homs.2 l₀))
  have eqg : g = g₀ := j.inj _ (mem_homs.2 lg) _ (mem_homs.2 l₀) (h.function_ext comp.1 c₀.1 (fun U hu =>
    (all_zero U hu).trans (((ev g₀ l₀ U hu).trans (constantMap_value h _ (bm U hu))).symm)))
  intro x hx
  exact (eg x hx).symm.trans ((congrArg (fun t => h.value t x) eqg).trans (constantMap_value h _ hx))

end Cotorsion.GBC.BoundedGraph.Charts

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

/-- Equation (1) of §2, in every two-sorted GBC model. -/
theorem hom_injections_kernel_zero (N : NaturalNumbers h) {I S : M} (oi : OrdinalIn r I)
    (inf : SubsetOf r N.set I) (initial : ∀ b, r b I → ∀ f, ¬ Injection h I b f)
    (sub : SubsetOf r S (objects h I))
    (sk : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃! C, r C S ∧ Isomorphic h G C)
    (T : ReverseGraphSystem h)
    (large : ∀ i, OrdinalIn r i → ∀ f, ¬ Injection h (h.first (T.obj i)) I f)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬ Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {α β f : M} (oα : OrdinalIn r α) (oβ : OrdinalIn r β)
    (lin : Linear h ((twoElementAlgebra N I S).fields 0)
      (linearization N (injections _ (T.graph β oβ)) I S).fields (augmentationKernel N I S (stage T I oα)) f) :
    ∀ x, r x ((linearization N (injections _ (T.graph β oβ)) I S).fields 0) →
      h.value f x = (augmentationKernel N I S (stage T I oα)) 1 := by
  let H := T.obj β
  let F := stage T I oα
  obtain ⟨D⟩ := charts (h := h) sk H
  obtain ⟨p,ip⟩ := N.product_injection_of_initial oi inf initial
  obtain ⟨g,_,unique⟩ := T.unique_presheaf large inc oα oβ
  apply D.hom_kernel_zero_of_support sub (T.graph β oβ) N F ip _ lin
  intro z Z
  obtain ⟨B,hB,next⟩ := D.support_elements sub (T.graph β oβ) N F Z oi inf initial
  refine ⟨B,hB,fun U hu => ?_⟩
  have same (x : M) (hx : r x (support (TwoElementRing.coefficients N) (F.basis S) (h.value z U))) :
      x = h.opair (D.rep U) (ReverseGraphSystem.restrictElement h (D.inc U) g) := by
    obtain ⟨w,cw,eq,mem,compat⟩ := next U hu.1 hu.2 x hx
    have localSection : D.PresheafSection T I α U w :=
      ⟨fun A ha => mem A ha.1 ha.2,fun A ha V hv av => compat A ha.1 ha.2 V hv.1 av⟩
    obtain ⟨Q⟩ := tailCover N ip ⟨_,inf _ N.zero_mem⟩ hu.1
    obtain ⟨b,⟨mb,res⟩,_⟩ := D.glue_presheaf Q hu.1 (T.graph β oβ) T oα cw localSection
    have eg := unique b mb
    rw [← eg]
    exact eq.trans (congrArg (h.opair (D.rep U)) (res U ⟨hu.1,fun _ m => m⟩).symm)
  exact fun x hx y hy => (same x hx).trans (same y hy).symm

end Cotorsion.GBC.BoundedGraph.Presheaf
