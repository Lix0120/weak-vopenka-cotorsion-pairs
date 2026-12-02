import WvpCpc.GBC.PresheafSupport
import WvpCpc.GBC.InfiniteCardinality

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {I S H : M} (D : Charts (h := h) H I S) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)

theorem restrictionArrow_class {U V : M → M} (cU : h.ClassMap U) (cV : h.ClassMap V) :
    h.ClassMap (fun p => D.restrictionArrow (U p) (V p)) :=
  ((cU.comp h D.rep_class).pair h ((cV.comp h D.rep_class).pair h
    (D.factor_class cV (cU.comp h D.inc_class)))).comp h (Basis.ofArrow_class h)

theorem factor_chain {U V W : M} (hu : r U (smallSubsets h H I)) (hv : r V (smallSubsets h H I))
    (hw : r W (smallSubsets h H I)) (uv : SubsetOf r U V) (vw : SubsetOf r V W) :
    h.compose (D.factor V (D.inc U)) (D.factor W (D.inc V)) = D.factor W (D.inc U) := by
  let cu := D.chart U hu
  let cv := D.chart V hv
  let cw := D.chart W hw
  have iuv := Model.IsFunction_mono cu.forward_func uv
  have ivw := Model.IsFunction_mono cv.forward_func vw
  have iuw := Model.IsFunction_mono iuv vw
  have tuv := h.compose_function iuv cv.back_func
  have tvw := h.compose_function ivw cw.back_func
  apply h.function_ext (h.compose_function tuv tvw) (h.compose_function iuw cw.back_func)
  intro x hx
  rw [h.compose_value tuv hx,h.compose_value ivw (h.value_mem tuv hx),h.compose_value iuv hx,
    cv.right_value (h.value_mem iuv hx),h.compose_value iuw hx]

include sub gH in
theorem act_restriction_comp (F : Presheaf h) {U V W x : M} (hu : r U (smallSubsets h H I))
    (hv : r V (smallSubsets h H I)) (hw : r W (smallSubsets h H I)) (uv : SubsetOf r U V)
    (vw : SubsetOf r V W) (hx : r x (F.carrier S)) :
    F.act (D.restrictionArrow U V) (F.act (D.restrictionArrow V W) x) = F.act (D.restrictionArrow U W) x := by
  let P := D.stage_presentation sub gH
  have vw' : r (D.restrictionArrow V W) (injectiveCarrier h I S) := P.res_mem V hv W hw vw
  have uv' : r (D.restrictionArrow U V) (injectiveCarrier h I S) := P.res_mem U hu V hv uv
  rw [← F.mul_act vw' uv' hx]
  apply congrArg (fun a => F.act a x)
  change Basis.mul h (Basis.ofArrow h _) (Basis.ofArrow h _) = Basis.ofArrow h _
  simp only [Basis.mul_arrows,comp,source_tag,target_tag,arrow_tag,ite_true,D.factor_chain hu hv hw uv vw]

include sub gH in
/-- Each element of the support at a stage of maximal size has a compatible family
of extensions on the tail. The class function gives a set function on every set of stages. -/
theorem support_sections (N : NaturalNumbers h) (F : Presheaf h) {z : M} (Z : D.Compatible N F z)
    (oi : OrdinalIn r I) (inf : SubsetOf r N.set I) (initial : ∀ b, r b I → ∀ f, ¬ Injection h I b f) :
    let S₀ (U : M) := support (TwoElementRing.coefficients N) (F.basis S) (h.value z U)
    ∃ B, r B (smallSubsets h H I) ∧ ∀ A, r A (smallSubsets h H I) → SubsetOf r B A →
      ∀ x, r x (S₀ A) → ∃ w : M → M, h.ClassMap w ∧ w A = x ∧
      (∀ U, r U (smallSubsets h H I) → SubsetOf r A U → r (w U) (S₀ U)) ∧
      ∀ U, r U (smallSubsets h H I) → SubsetOf r A U → ∀ V, r V (smallSubsets h H I) →
        SubsetOf r U V → F.act (D.restrictionArrow U V) (w V) = w U := by
  let k := TwoElementRing.coefficients N
  let S₀ (U : M) := support k (F.basis S) (h.value z U)
  let res (U V : M) := F.act (D.restrictionArrow U V)
  have carrier {U i : M} (m : r i (S₀ U)) : r i (F.carrier S) :=
    F.mem_carrier.2 (Or.inr ((mem_support k).1 m).1)
  obtain ⟨p,ip⟩ := N.product_injection_of_initial oi inf initial
  obtain ⟨B,hB,stable⟩ := D.stable_support sub gH N F ip Z
  refine ⟨B,hB,fun A ha ba x hx => ?_⟩
  have aa : SubsetOf r A A := fun _ m => m
  have bij {U V : M} (hu : r U (smallSubsets h H I)) (au : SubsetOf r A U)
      (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) :=
    stable U hu (fun i m => au i (ba i m)) V hv (fun i m => uv i (au i (ba i m))) uv
  have cs : h.ClassMap S₀ := support_class k (h.classMap_const _) ((h.classMap_const z).apply h h.classMap_id)
  have cr := D.restrictionArrow_class (h.classMap_const A) h.classMap_first
  let C := {p | r (h.second p) (S₀ (h.first p)) ∧ res A (h.first p) (h.second p) = x}
  have act : h.ClassMap (fun p => res A (h.first p) (h.second p)) := by
    simpa only [Function.comp_def,h.first_pair,h.second_pair,res] using (cr.pair h h.classMap_second).comp h F.act_class
  have cC : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_first.comp h cs))
    (act.equalizer h (h.classMap_const x))
  obtain ⟨w,cw,pick⟩ := h.choiceMap cC
  have rel (U j : M) : Rel r C U j ↔ r j (S₀ U) ∧ res A U j = x := by simp [C,h.rel_iff]
  have lift (U : M) (hu : r U (smallSubsets h H I)) (au : SubsetOf r A U) :
      r (w U) (S₀ U) ∧ res A U (w U) = x := by
    obtain ⟨_,_,onto,ev⟩ := bij ha aa hu au
    obtain ⟨y,hy,e⟩ := onto.onto x hx
    exact (rel U _).1 (pick U ⟨y,(rel U y).2 ⟨hy,(ev y hy).symm.trans e⟩⟩)
  have compat (U : M) (hu : r U (smallSubsets h H I)) (au : SubsetOf r A U) (V : M)
      (hv : r V (smallSubsets h H I)) (uv : SubsetOf r U V) : res U V (w V) = w U := by
    obtain ⟨_,j,_,e⟩ := bij ha aa hu au
    obtain ⟨_,t,_,et⟩ := bij hu au hv uv
    obtain ⟨mw,ew⟩ := lift V hv (fun i m => uv i (au i m))
    have mv : r (res U V (w V)) (S₀ U) := by
      change r (F.act (D.restrictionArrow U V) (w V)) _
      rw [← et _ mw]
      exact h.value_mem t.func mw
    obtain ⟨mu,eu⟩ := lift U hu au
    apply j.inj _ mv _ mu
    rw [e _ mv,e _ mu]
    exact (D.act_restriction_comp sub gH F ha hu hv au uv (carrier mw)).trans (ew.trans eu.symm)
  exact ⟨w,cw,(compat A ha aa A ha aa).symm.trans (lift A ha aa).2,
    fun U hu au => (lift U hu au).1,compat⟩

include sub gH in
/-- Each basis element in the stabilized supports extends to compatible elements
of the sets F(rep U) on the tail. -/
theorem support_elements (N : NaturalNumbers h) (F : Presheaf h) {z : M} (Z : D.Compatible N F z)
    (oi : OrdinalIn r I) (inf : SubsetOf r N.set I) (initial : ∀ b, r b I → ∀ f, ¬ Injection h I b f) :
    ∃ B, r B (smallSubsets h H I) ∧ ∀ A, r A (smallSubsets h H I) → SubsetOf r B A →
      ∀ x, r x (support (TwoElementRing.coefficients N) (F.basis S) (h.value z A)) →
      ∃ t : M → M, h.ClassMap t ∧ x = h.opair (D.rep A) (t A) ∧
        (∀ U, r U (smallSubsets h H I) → SubsetOf r A U → r (t U) (F.obj (D.rep U))) ∧
        ∀ U, r U (smallSubsets h H I) → SubsetOf r A U → ∀ V, r V (smallSubsets h H I) →
          SubsetOf r U V → F.pull (D.factor V (D.inc U)) (t V) = t U := by
  obtain ⟨B,hB,family⟩ := D.support_sections sub gH N F Z oi inf initial
  refine ⟨B,hB,fun A ha ba x hx => ?_⟩
  obtain ⟨w,cw,e,mem,compat⟩ := family A ha ba x hx
  have rep (U : M) (hu : r U (smallSubsets h H I)) (au : SubsetOf r A U) :
      w U = h.opair (D.rep U) (h.second (w U)) ∧ r (h.second (w U)) (F.obj (D.rep U)) := by
    obtain ⟨C,_,v,hv,eq⟩ := F.mem_basis.1 ((mem_support _).1 (mem U hu au)).1
    have fix := compat U hu au U hu (fun _ m => m)
    rw [← eq] at fix ⊢
    change F.act (Basis.ofArrow h (tag h (D.rep U) (D.rep U) _)) (h.opair C v) = _ at fix
    rw [F.act_arrow,source_tag,target_tag] at fix
    have ec : D.rep U = C := by
      by_contra ne
      rw [if_neg ne] at fix
      apply h.not_mem_empty (h.upair C C)
      rw [fix]
      exact h.mem_upair.2 (Or.inl rfl)
    simp only [ec,h.second_pair,hv,and_self]
  refine ⟨h.second ∘ w,cw.comp h h.classMap_second,e.symm.trans (rep A ha (fun _ m => m)).1,
    fun U hu au => (rep U hu au).2,?_⟩
  intro U hu au V hv uv
  have cmp := compat U hu au V hv uv
  have av : SubsetOf r A V := fun i m => uv i (au i m)
  have eq := ((congrArg (F.act (D.restrictionArrow U V)) (rep V hv av).1.symm).trans cmp).trans
    (rep U hu au).1
  change F.act (Basis.ofArrow h (tag h (D.rep U) (D.rep V) _)) _ = _ at eq
  rw [F.act_arrow,target_tag,source_tag,arrow_tag,if_pos rfl] at eq
  exact (h.opair_inj eq).2

end Cotorsion.GBC.BoundedGraph.Charts
