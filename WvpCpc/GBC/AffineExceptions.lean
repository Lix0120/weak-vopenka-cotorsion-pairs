import WvpCpc.GBC.ProjectedFibers

namespace Cotorsion.GBC.Wilson.DirectedSet
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

theorem Directed.cone_cofinal {J a : M} (dir : Directed (r := r) J) (ha : r a J) : Cofinal (r := r) J (cone (h := h) J a) := by
  refine ⟨fun _ mi => (mem_cone.1 mi).1,?_⟩
  intro i hi
  obtain ⟨j,hj,aj,ij⟩ := dir a ha i hi
  exact ⟨_,mem_cone.2 ⟨hj,aj⟩,ij⟩

theorem Directed.cone {J : M} (dir : Directed (r := r) J) (a : M) : Directed (r := r) (DirectedSet.cone (h := h) J a) := by
  intro i mi j mj
  obtain ⟨l,hl,il,jl⟩ := dir i (mem_cone.1 mi).1 j (mem_cone.1 mj).1
  exact ⟨_,mem_cone.2 ⟨hl,fun x m => il x ((mem_cone.1 mi).2 _ m)⟩,il,jl⟩

end Cotorsion.GBC.Wilson.DirectedSet

namespace Cotorsion.GBC.BoundedGraph.Charts
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} (D : Charts (h := h) H I S) (F : Presheaf h) (k : Coefficients h) (z : M)
variable (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
local notation "J" => smallSubsets h H I
local notation "B" => D.reducedBasis F z
noncomputable section

def LinearSectionsZero := ∀ f, IsFunction r J (h.range f) f →
  (∀ i, r i J → r (h.value f i) (coefficients k (B i))) →
  (∀ i, r i J → ∀ j, r j J → SubsetOf r i j → h.value (D.push F k z i j) (h.value f j) = h.value f i) →
  ∀ i, r i J → h.value f i = FreeModule.zero k (B i)

def linearSystems (mz : r z (F.obj H)) : InverseSystems h J J where
  obj _ i := coefficients k (B i)
  obj_class _ ci := (ci.comp h (D.reducedBasis_class F z)).comp h (carrier_class k.naturals k.fields)
  res _ i j x := h.value (D.push F k z i j) x
  res_class _ ci cj cx := (D.push_class F k z ci cj).apply h cx
  mem _ _ _ hi _ hj ij _ mx := h.value_mem (D.push_spec F k z sub gH hi hj ij).1.func mx
  self _ _ _ hi x mx := congrArg Subtype.val (D.pushMap_self F k z sub gH hi ⟨x,mx⟩)
  comp _ _ _ hi _ hj _ hl ij jl x mx := congrArg Subtype.val (D.pushMap_comp F k z sub gH mz hi hj hl ij jl ⟨x,mx⟩)

namespace Translations
variable {D F k z} (T : D.Translations F k z) {a : M} (mz : r z (F.obj H)) (ha : r a (smallSubsets h H I))

def origin (_b i : M) := FreeModule.zero k (B i)
theorem origin_class {b i : M → M} (_ : h.ClassMap b) (ci : h.ClassMap i) :
    h.ClassMap (fun p => origin (D := D) (F := F) (k := k) (z := z) (b p) (i p)) :=
  (ci.comp h (D.reducedBasis_class F z)).comp h (zero_class k)

private theorem origin_mem (a b i : M) :
    r (FreeModule.zero k (B i)) (fixed (D := D) (F := F) (k := k) (z := z) a b i) :=
  mem_fixed.2 ⟨zero_mem k _,map_zero _⟩

theorem finite_bad (dir : Directed (r := r) J) (bounded : BoundedSubadditive k.naturals J) :
    ∃ n, k.naturals.HasSize ((T.systems sub gH mz (a := a) ha).exceptions (origin (D := D) (F := F) (k := k) (z := z)) (fun cb ci => origin_class (D := D) (F := F) (k := k) (z := z) cb ci) a) n := by
  apply InverseSystems.finite_exceptions _ _ _ k.naturals (dir.cone a) (bounded.cone k.naturals a)
    (fun b _ i _ => origin_mem a b i) _ (mem_cone.2 ⟨ha,fun _ m => m⟩)
  intro i hi j hj ij
  obtain ⟨mi,_⟩ := mem_cone.1 hi
  obtain ⟨mj,_⟩ := mem_cone.1 hj
  apply D.finite_masks F k z (T.vector mi mj ij)
  intro b mb e
  have bad := (InverseSystems.mem_differences _ _ _).1 mb
  apply bad.2
  apply congrArg Subtype.val (show T.restriction sub gH a b mi mj ij 0 = 0 from ?_)
  rw [restriction,map_zero,e,zero_add]

theorem section_unique (dir : Directed (r := r) J) (zero : D.LinearSectionsZero F k z) {b s t : M}
    (hs : (T.systems sub gH mz (a := a) ha).Section b s) (ht : (T.systems sub gH mz (a := a) ha).Section b t) : s=t := by
  let L := D.linearSystems F k z sub gH mz
  let V := cone (h := h) J a
  let x (i : M) (hi : r i V) : Vector k (B i) := ⟨_,(mem_fixed.1 (hs.mem i hi)).1⟩
  let y (i : M) (hi : r i V) : Vector k (B i) := ⟨_,(mem_fixed.1 (ht.mem i hi)).1⟩
  let diff (i : M) := subValue k (B i) (h.value s i) (h.value t i)
  have cd : h.ClassMap diff := subValue_class k (D.reducedBasis_class F z) ((h.classMap_const s).apply h h.classMap_id)
    ((h.classMap_const t).apply h h.classMap_id)
  have value (i : M) (hi : r i V) : diff i = (x i hi - y i hi).1 := subValue_eq k (x i hi) (y i hi)
  have compat (i : M) (hi : r i V) (j : M) (hj : r j V) (ij : SubsetOf r i j) :
      L.res a i j (diff j) = diff i := by
    let mi := (mem_cone.1 hi).1
    let mj := (mem_cone.1 hj).1
    have sx : T.restriction sub gH a b mi mj ij (x j hj) = x i hi := Subtype.ext (hs.restrict i hi j hj ij)
    have sy : T.restriction sub gH a b mi mj ij (y j hj) = y i hi := Subtype.ext (ht.restrict i hi j hj ij)
    rw [value j hj,value i hi]
    apply congrArg Subtype.val (show D.pushMap F k z sub gH mi mj ij (x j hj-y j hj)=x i hi-y i hi from ?_)
    rw [map_sub,← sx,← sy,restriction,restriction,add_sub_add_right_eq_sub]
  obtain ⟨f,sec,ev⟩ := L.extend ha dir (dir.cone_cofinal ha) cd
    (fun i hi => (value i hi).symm ▸ (x i hi - y i hi).2) compat
  apply h.function_ext (Model.IsFunction_mono hs.func (Z := h.unionPair (h.range s) (h.range t)) (fun _ m => h.mem_unionPair.2 (Or.inl m)))
    (Model.IsFunction_mono ht.func (fun _ m => h.mem_unionPair.2 (Or.inr m)))
  intro i hi
  have mi := (mem_cone.1 hi).1
  have zval := zero f sec.func sec.mem sec.restrict i mi
  have identical := L.self a ha i mi _ ((value i hi).symm ▸ (x i hi-y i hi).2)
  have e := ((ev i mi i hi (fun _ m => m)).trans identical).symm.trans zval
  have e' : x i hi-y i hi = 0 := Subtype.ext ((value i hi).symm.trans e)
  exact congrArg Subtype.val (sub_eq_zero.mp e')

end Translations
end
end Cotorsion.GBC.BoundedGraph.Charts
