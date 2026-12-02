import WvpCpc.GBC.CoherentEndHom

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem linear_class {s f : M → M} {X Y : M → Fields M} (cs : h.ClassMap s) (cx : ∀ i, h.ClassMap (fun p => X p i))
    (cy : ∀ i, h.ClassMap (fun p => Y p i)) (cf : h.ClassMap f) : {p | Linear h (s p) (X p) (Y p) (f p)} ∈ classes := by
  let z : Fin 10 → M → M := ![s,fun p => X p 0,fun p => X p 1,fun p => X p 2,fun p => X p 3,
    fun p => Y p 0,fun p => Y p 1,fun p => Y p 2,fun p => Y p 3,f]
  have proof := h.formula_class (AlgebraFormula.linear (k:=0)) (K:=Fin.elim0) (fun i => i.elim0) z (fun i => by
    fin_cases i <;> first | exact cs | exact cf | exact cx _ | exact cy _)
  convert proof using 1
  ext p
  simp only [Set.mem_setOf_eq,interpret_linear]
  have eta (A : Fields M) : ![A 0,A 1,A 2,A 3]=A := by funext i; fin_cases i <;> rfl
  change Linear h _ (X p) (Y p) _ ↔ Linear h _ ![X p 0,X p 1,X p 2,X p 3] ![Y p 0,Y p 1,Y p 2,Y p 3] _
  rw [eta,eta]
  rfl

theorem homs_class {s : M → M} {X Y : M → Fields M} (cs : h.ClassMap s) (cx : ∀ i, h.ClassMap (fun p => X p i))
    (cy : ∀ i, h.ClassMap (fun p => Y p i)) : h.ClassMap (fun p => homs (h:=h) (s p) (X p) (Y p)) := by
  have c := linear_class (h.classMap_first.comp h cs) (X:=X ∘ h.first) (Y:=Y ∘ h.first)
    (fun i => h.classMap_first.comp h (cx i)) (fun i => h.classMap_first.comp h (cy i)) h.classMap_second
  convert h.classMap_classSection c h.classMap_id (ModelOps.classMap_functions h (cx 0) (cy 0)) using 1
  funext p
  apply h.extensional
  intro x
  simp only [mem_homs,h.mem_classSection,h.mem_functions,Function.comp_apply,h.first_pair,h.second_pair,Set.mem_setOf_eq]
  exact ⟨fun m=>⟨m.func,m⟩,And.right⟩

private theorem function_class {D F val : M → M} (cd : h.ClassMap D) (cv : h.ClassMap val)
    (fn : ∀ p, ∃ Z, IsFunction r (D p) Z (F p))
    (ev : ∀ p i, r i (D p) → h.value (F p) i=val (h.opair p i)) : h.ClassMap F := by
  convert cv.table h cd using 1
  funext p
  obtain ⟨Z,f⟩ := fn p
  obtain ⟨_,g,et⟩ := h.table_function cv p (D p)
  apply h.function_ext f (h.IsFunction_of_values g (fun i mi => (et _ mi).symm ▸ ((ev _ _ mi) ▸ h.value_mem f mi)))
  exact fun i mi => (ev p i mi).trans (et _ mi).symm

private theorem binary_class {A B F val : M → M} (cA : h.ClassMap A) (cB : h.ClassMap B) (cv : h.ClassMap val)
    (fn : ∀ p, ∃ Z, IsFunction r (A p) (h.functions (B p) Z) (F p))
    (ev : ∀ p i, r i (A p) → ∀ j, r j (B p) → h.bin (F p) i j=val (h.opair (h.opair p i) j)) : h.ClassMap F := by
  let inner (q : M) := h.table val cv q (B (h.first q))
  have ci : h.ClassMap inner := cv.table h (h.classMap_first.comp h cB)
  apply function_class cA ci (fun p => let ⟨Z,f⟩ := fn p; ⟨_,f⟩)
  intro p i mi
  obtain ⟨Z,f⟩ := fn p
  have ft := h.mem_functions.1 (h.value_mem f mi)
  obtain ⟨_,gt,et⟩ := h.table_function cv (h.opair p i) (B p)
  have g := h.IsFunction_of_values gt (fun j mj => (et _ mj).symm ▸ ((ev p i mi j mj) ▸ (show r (h.bin (F p) i j) Z from h.value_mem ft mj)))
  change h.value (F p) i=h.table val cv (h.opair p i) (B (h.first (h.opair p i)))
  rw [h.first_pair]
  exact h.function_ext ft g (fun j mj => (ev p i mi j mj).trans (et _ mj).symm)

theorem sumMap_class_uniform {D a f g : M → M} (cD : h.ClassMap D) (ca : h.ClassMap a) (cf : h.ClassMap f) (cg : h.ClassMap g) :
    h.ClassMap (fun p => sumMap (h:=h) (D p) (a p) (f p) (g p)) := by
  let cv := ((h.classMap_first.comp h ca).apply h ((h.classMap_first.comp h cf).apply h h.classMap_second)).apply h
    ((h.classMap_first.comp h cg).apply h h.classMap_second)
  apply function_class cD cv
  · intro p
    unfold sumMap
    obtain ⟨Z,F,_⟩ := h.table_function _ (h.opair (f p) (g p)) (D p)
    exact ⟨Z,F⟩
  · intro p i mi
    simpa only [h.first_pair,h.second_pair,Function.comp_apply] using (sumMap_value (a p) (f:=f p) (g:=g p) mi)

private theorem op_range {op : M → M} (c : h.ClassMap op) (A B : M) :
    ∃ Z, IsFunction r A (h.functions B Z) (operation A B c) := by
  obtain ⟨Z,k,fv,ev,_⟩ := c.onSet h (h.product A B)
  exact ⟨Z,operation_func c (fun x mx y my => (ev _ (h.pair_mem_product.2 ⟨mx,my⟩)) ▸ h.value_mem fv (h.pair_mem_product.2 ⟨mx,my⟩))⟩

theorem addition_class {I a H : M → M} (cI : h.ClassMap I) (ca : h.ClassMap a) (cH : h.ClassMap H) :
    h.ClassMap (fun p => addition (h:=h) (I p) (a p) (H p)) := by
  let base := h.classMap_first.comp h h.classMap_first
  let cv := sumMap_class_uniform (base.comp h cI) (base.comp h ca) (h.classMap_first.comp h h.classMap_second) h.classMap_second
  apply binary_class cH cH cv (fun p => op_range _ _ _)
  intro p x mx y my
  simpa only [h.first_pair,h.second_pair,Function.comp_apply] using addition_eq (h:=h) (I:=I p) (a:=a p) mx my

theorem action_class {E H : M → M} (ce : h.ClassMap E) (ch : h.ClassMap H) : h.ClassMap (fun p => action (h:=h) (E p) (H p)) := by
  apply binary_class ce ch (h.classMap_compose (h.classMap_first.comp h h.classMap_second) h.classMap_second) (fun p => op_range _ _ _)
  intro p x mx y my
  simpa only [h.first_pair,h.second_pair,Function.comp_apply] using action_eq (h:=h) mx my

theorem constantMap_class {D z : M → M} (cd : h.ClassMap D) (cz : h.ClassMap z) : h.ClassMap (fun p => constantMap h (D p) (z p)) := by
  apply function_class cd (h.classMap_first.comp h cz) (fun p => ?_) (fun p i mi => by simpa only [h.first_pair,Function.comp_apply] using constantMap_value h (z p) mi)
  obtain ⟨Z,f,_⟩ := h.table_function (h.classMap_const (z p)) h.emptySet (D p)
  exact ⟨Z,f⟩

theorem phi_class (R : RingFields M) {G X : M → Fields M} (cg : ∀ i, h.ClassMap (fun p => G p i))
    (cx : ∀ i, h.ClassMap (fun p => X p i)) (i : Fin 4) : h.ClassMap (fun p => phi (h:=h) R (G p) (X p) i) := by
  have ch := homs_class (h.classMap_const (R 0)) cg cx
  fin_cases i
  · exact ch
  · exact constantMap_class (cg 0) (cx 1)
  · exact addition_class (cg 0) (cx 2) ch
  · exact action_class (homs_class (h.classMap_const (R 0)) cg cg) ch

theorem post_class (R : RingFields M) {G X : M → Fields M} {f : M → M} (cg : ∀ i, h.ClassMap (fun p => G p i))
    (cx : ∀ i, h.ClassMap (fun p => X p i)) (cf : h.ClassMap f) : h.ClassMap (fun p => post (h:=h) R (G p) (X p) (f p)) := by
  apply function_class (homs_class (h.classMap_const (R 0)) cg cx) (h.classMap_compose h.classMap_second (h.classMap_first.comp h cf))
  · intro p
    obtain ⟨Z,F,_⟩ := h.table_function (h.classMap_compose h.classMap_second (h.classMap_const (f p))) h.emptySet (homsOf (h:=h) R (G p) (X p))
    exact ⟨Z,F⟩
  · intro p i mi
    simpa only [h.first_pair,h.second_pair,Function.comp_apply] using (post_value (e:=f p) (mem_homs.1 mi))

end
end Cotorsion.GBC.InternalModule.CoherentEnd
