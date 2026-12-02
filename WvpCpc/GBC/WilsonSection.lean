import WvpCpc.GBC.FirstStage

namespace Cotorsion.GBC.InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {C : Fin 2 → Set M} {R : RingFields M}

namespace IsLimit

/-- The projections of an internal limit distinguish linear maps with the same domain. -/
theorem hom_ext {D : Diagram M} {Y : Fields M} {π : M} (L : D.IsLimit h C R Y π)
    {X : Fields M} (modX : RightModule h R X) {f g : M}
    (hf : Linear h (R 0) X Y f) (hg : Linear h (R 0) X Y g)
    (same : ∀ i, r i D.I → ∀ x, r x (X 0) →
      h.value (h.value π i) (h.value f x) = h.value (h.value π i) (h.value g x)) : f = g := by
  let c (p : M) := h.compose f (h.value π (h.second p))
  have cc : h.ClassMap c := h.classMap_compose (h.classMap_const f) (Model.ClassMap.apply h (h.classMap_const π) h.classMap_second)
  let F := h.table c cc h.emptySet D.I
  have ev (i : M) (hi : r i D.I) : h.value F i = h.compose f (h.value π i) := by simp [F,h.table_val _ _ _ _ hi,c]
  have cone : D.IsCone h R X F := by
    refine ⟨fun i hi => ev i hi ▸ Linear.compose h modX hf (L.2.1.1 i hi),?_⟩
    intro i hi j hj e x hx
    rw [ev i hi,ev j hj,h.compose_value hf.func hx,h.compose_value hf.func hx]
    exact L.2.1.2 i hi j hj e _ (h.value_mem hf.func hx)
  have H := L.2.2 X ((isModule_iff_rightModule h C R _).2 modX) F cone
  have fac (i : M) (hi : r i D.I) (x : M) (hx : r x (X 0)) :
      h.value (h.value π i) (h.value f x) = h.value (h.value F i) x := by rw [ev,h.compose_value hf.func hx]; exact hi
  exact H.unique ⟨hf,fac⟩ ⟨hg,fun i hi x hx => (same i hi x hx).symm.trans (fac i hi x hx)⟩

end IsLimit

namespace IsRecursion
variable {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
include T

/-- The calculation at the critical point. The class map on the κ-th stage has its values
in the image module. Projection at κ+1 gives the internal linear section. -/
theorem section_of_projection (hX : RightModule h R X₀) {κ : M} (oκ : OrdinalIn r κ)
    (ne : κ ≠ h.emptySet) (lim : h.successor (h.unionSet κ) ≠ κ)
    (Y : Fields M) (j : M → M) (cj : h.ClassMap j) (q : M)
    (hq : Linear h (R 0) Y (towerObject h G (h.successor κ)) q)
    (mem : ∀ x, r x (towerObject h G κ 0) → r (j x) (Y 0))
    (add : ∀ x, r x (towerObject h G κ 0) → ∀ y, r y (towerObject h G κ 0) →
      j (h.bin (towerObject h G κ 2) x y) = h.bin (Y 2) (j x) (j y))
    (smul : ∀ a, r a (R 0) → ∀ x, r x (towerObject h G κ 0) →
      j (h.bin (towerObject h G κ 3) a x) = h.bin (Y 3) a (j x))
    (lower : ∀ i, r i κ → ∀ x, r x (towerObject h G κ 0) →
      h.value (towerMap h G i (h.successor κ)) (h.value q (j x)) = h.value (towerMap h G i κ) x) :
    HasSection h C R (towerObject h G (h.successor κ)) (towerObject h G κ) (towerMap h G κ (h.successor κ)) := by
  let X := towerObject h G κ
  obtain ⟨_,J,jf,ev,_⟩ := cj.onSet h (X 0)
  have jLin : Linear h (R 0) X Y J :=
    ⟨h.IsFunction_of_values jf (fun x hx => ev x hx ▸ mem x hx),fun x hx y hy => by
      rw [ev _ (h.bin_mem (T.module hX oκ).add_func hx hy),ev x hx,ev y hy]; exact add x hx y hy,
      fun a ha x hx => by rw [ev _ (h.bin_mem (T.module hX oκ).smul_func ha hx),ev x hx]; exact smul a ha x hx⟩
  let s := h.compose J q
  have hS := Linear.compose h (T.module hX oκ) jLin hq
  have ks := (h.mem_successor κ κ).2 (Or.inl rfl)
  let p := towerMap h G κ (h.successor κ)
  have lin := T.linear hX (h.successor_ordinal oκ) ks
  obtain ⟨v,_,dom,_,L⟩ := T.continuous hX oκ ne lim
  have eq := L.hom_ext (T.module hX oκ) (Linear.compose h (T.module hX oκ) hS lin) (Linear.identity h X (T.module hX oκ)) (by
    intro i hi x hx
    have ik : r i κ := dom ▸ hi
    change h.value (towerMap h G i κ) (h.value (h.compose s p) x) =
      h.value (towerMap h G i κ) (h.value (h.identity (X 0)) x)
    rw [h.compose_value hS.func hx,h.identity_value hx]
    have hs := h.value_mem hS.func hx
    calc
      _ = h.value (towerMap h G i (h.successor κ)) (h.value s x) := T.commutes hX (h.successor_ordinal oκ) ks ik hs
      _ = _ := by rw [show h.value s x = _ from h.compose_value jLin.func hx,ev x hx]; exact lower i ik x hx)
  apply (hasSection_iff h C).2
  refine ⟨s,hS,fun x hx => ?_⟩
  exact (h.compose_value hS.func (g := p) hx).symm.trans ((congrArg (fun z => h.value z x) eq).trans (h.identity_value hx))

end IsRecursion
end Cotorsion.GBC.InternalModule.Diagram
