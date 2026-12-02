import WvpCpc.GBC.BilinearExtension

namespace Cotorsion.GBC.InternalModule.FreeModule.Bilinear
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

/-- Simultaneous bilinear extension for a class of sets of generators and a class of values on their pairs. -/
theorem family {I J K f : M → M} (cI : h.ClassMap I) (cJ : h.ClassMap J) (cK : h.ClassMap K) (cf : h.ClassMap f) :
    ∃ t : M → M, h.ClassMap t ∧ ∀ p,
      (∀ i, r i (I p) → ∀ j, r j (J p) → r (f (h.opair (h.opair p i) j)) (coefficients N (K p))) →
      ∃ B : Bilinear N (I p) (J p) (K p), B.table = t p ∧
        ∀ i : Point (r:=r) (I p), ∀ j : Point (r:=r) (J p), (B.op (basisVector N i) (basisVector N j)).1 = f (h.opair (h.opair p i.1) j.1) := by
  let row (z : M) := h.table f cf z (J (h.first z))
  have cr : h.ClassMap row := cf.table h (h.classMap_first.comp h cJ)
  let rmap (z : M) := lift N (J (h.first z)) (fields N (K (h.first z))) (row z)
  have crm : h.ClassMap rmap := lift_class N (h.classMap_first.comp h cJ) (fun k => (h.classMap_first.comp h cK).comp h (fields_class N k)) cr
  let eval (z : M) := h.value (rmap (h.opair (h.first (h.first z)) (h.second z))) (h.second (h.first z))
  have ce : h.ClassMap eval := (((h.classMap_first.comp h h.classMap_first).pair h h.classMap_second).comp h crm).apply h (h.classMap_first.comp h h.classMap_second)
  let col (z : M) := h.table eval ce z (I (h.first z))
  have cc : h.ClassMap col := ce.table h (h.classMap_first.comp h cI)
  let cmap (z : M) := lift N (I (h.first z)) (fields N (K (h.first z))) (col z)
  have ccm : h.ClassMap cmap := lift_class N (h.classMap_first.comp h cI) (fun k => (h.classMap_first.comp h cK).comp h (fields_class N k)) cc
  let atPair (z : M) := h.value (cmap (h.opair (h.first (h.first z)) (h.second z))) (h.second (h.first z))
  have c : h.ClassMap atPair := (((h.classMap_first.comp h h.classMap_first).pair h h.classMap_second).comp h ccm).apply h (h.classMap_first.comp h h.classMap_second)
  let A := coefficients N ∘ I
  let D := coefficients N ∘ J
  have cA : h.ClassMap A := cI.comp h (carrier_class N.naturals N.fields)
  have cD : h.ClassMap D := cJ.comp h (carrier_class N.naturals N.fields)
  let t := h.binaryTable c (X:=A) cD
  refine ⟨t,h.classMap_binaryTable c cA cD,fun p mem => ?_⟩
  let u (x : M) := f (h.opair (h.opair p (h.first x)) (h.second x))
  have cu : h.ClassMap u := (((h.classMap_const p).pair h h.classMap_first).pair h h.classMap_second).comp h cf
  obtain ⟨B,bval⟩ := of_basis N cu (fun i hi j hj => by simpa [u] using mem i hi j hj)
  have rows (i : Point (r:=r) (I p)) (y : Vector N (J p)) :
      h.value (rmap (h.opair p i.1)) y.1 = (B.op (basisVector N i) y).1 := by
    have fr : IsFunction r (J p) (coefficients N (K p)) (row (h.opair p i.1)) := by
      obtain ⟨_,ff,ev⟩ := h.table_function cf (h.opair p i.1) (J p)
      simpa [row] using h.IsFunction_of_values ff (fun j hj => ev j hj ▸ mem i.1 i.2 j hj)
    have e := lift_spec N (module N (K p)) fr
    have H : mapOfCode N e.1 = B.op (basisVector N i) := (coded_mapOfCode N e.1).ext N (B.right _) (fun j => Subtype.ext (by
      simpa [row,h.table_val _ _ _ _ j.2,u] using (e.2 j.1 j.2).trans (by
        apply Eq.trans _ (bval i j).symm
        simp [row,h.table_val _ _ _ _ j.2,u])))
    simpa [rmap,mapOfCode] using congrArg Subtype.val (LinearMap.congr_fun H y)
  have values (x : Vector N (I p)) (y : Vector N (J p)) : atPair (h.opair (h.opair p x.1) y.1) = (B.op x y).1 := by
    have atI (i : Point (r:=r) (I p)) : h.value (col (h.opair p y.1)) i.1 = (B.op (basisVector N i) y).1 := by
      simpa [col,h.table_val _ _ _ _ i.2,eval] using rows i y
    have fc : IsFunction r (I p) (coefficients N (K p)) (col (h.opair p y.1)) := by
      obtain ⟨_,ft,_⟩ := h.table_function ce (h.opair p y.1) (I p)
      simp only [col,h.first_pair]
      exact h.IsFunction_of_values ft (fun i hi => (show h.value (h.table eval ce (h.opair p y.1) (I p)) i = _ by simpa [col] using atI ⟨i,hi⟩) ▸ (B.op (basisVector N ⟨i,hi⟩) y).2)
    have e := lift_spec N (module N (K p)) fc
    have H : mapOfCode N e.1 = B.op.flip y := (coded_mapOfCode N e.1).ext N (B.left y) (fun i =>
      Subtype.ext ((e.2 i.1 i.2).trans (atI i)))
    simpa [atPair,cmap,mapOfCode] using congrArg Subtype.val (LinearMap.congr_fun H x)
  have ft : IsFunction r (A p) (h.functions (D p) (coefficients N (K p))) (t p) :=
    h.binaryTable_function c cD (fun x hx y hy => values ⟨x,hx⟩ ⟨y,hy⟩ ▸ (B.op ⟨x,hx⟩ ⟨y,hy⟩).2)
  refine ⟨B,h.function_ext B.func ft (fun x hx => h.function_ext (h.mem_functions.1 (h.value_mem B.func hx))
    (h.mem_functions.1 (h.value_mem ft hx)) (fun y hy => ?_)),fun i j => by simpa [u] using bval i j⟩
  exact (B.value ⟨x,hx⟩ ⟨y,hy⟩).trans ((values ⟨x,hx⟩ ⟨y,hy⟩).symm.trans (h.binaryTable_val (i:=p) c cD hx hy).symm)

end
end Cotorsion.GBC.InternalModule.FreeModule.Bilinear
