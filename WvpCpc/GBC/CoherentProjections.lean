import WvpCpc.GBC.ProjectionErrors
import WvpCpc.GBC.CompatibleLiftGame
import WvpCpc.GBC.AffineExceptions

namespace Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
open InverseSystem.Material InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D B : M} (T : InverseSystems h D B) (b : M)
noncomputable section

def onSubset {J : M} (sub : SubsetOf r J D) : InverseSystems h J B where
  obj := T.obj
  obj_class := T.obj_class
  res := T.res
  res_class := T.res_class
  mem c mc i mi j mj := T.mem c mc i (sub _ mi) j (sub _ mj)
  self c mc i mi := T.self c mc i (sub _ mi)
  comp c mc i mi j mj l ml := T.comp c mc i (sub _ mi) j (sub _ mj) l (sub _ ml)

private theorem cardLE_of_sameSize {N : NaturalNumbers h} {X Y n : M} (sx : N.HasSize X n) (sy : N.HasSize Y n) : CardLE h X Y := by
  obtain ⟨_,_,_,onto⟩ := sx
  obtain ⟨_,back,_⟩ := onto.section_injection
  obtain ⟨_,_,inj,_⟩ := sy
  exact ⟨_,back.then_inj inj⟩

/-- Projection onto the coordinates in the hull gives compatible lifts on
a cone where the cardinal of the error is constant. -/
theorem coherent_projections (k : Coefficients h) (mb : r b B) {basis : M → M} (cb : h.ClassMap basis)
    (obj : ∀ i, r i D → T.obj b i = coefficients k (basis i))
    (contract : ∀ i, r i D → ∀ j, r j D → SubsetOf r i j → ∀ v, r v (T.obj b j) →
      ∀ w, r w (T.obj b j) → CardLE h (errorSet (h:=h) (basis i) (T.res b i j v) (T.res b i j w)) (errorSet (h:=h) (basis j) v w))
    {J : M} (sub : SubsetOf r J D) (ne : ∃ i, r i J) (dir : Directed (r:=r) J)
    (seq : ∀ z, IsFunction r k.naturals.set J z → ∃ i, r i J ∧ ∀ n, r n k.naturals.set → SubsetOf r (h.value z n) i)
    {A : M} (mA : r A D) (above : ∀ i, r i J → SubsetOf r i A) {K : M → M} (cK : h.ClassMap K)
    (closed : ∀ i, r i J → ∀ j, r j J → SubsetOf r i j → ∀ x, r x (T.obj b j) →
      SubsetOf r (support k (basis j) x) (K j) → SubsetOf r (support k (basis i) (T.res b i j x)) (K i)) :
    ∃ s, (T.onSubset sub).Section b s ∧ ∀ i, r i J → SubsetOf r (support k (basis i) (h.value s i)) (K i) := by
  let z := zero k (basis A)
  have mz : r z (T.obj b A) := (obj A mA).symm ▸ zero_mem k _
  let y (i : M) := T.res b i A z
  have cy : h.ClassMap y := T.res_class (h.classMap_const _) h.classMap_id (h.classMap_const _) (h.classMap_const _)
  have my {i : M} (mi : r i J) := T.mem b mb i (sub _ mi) A mA (above i mi) z mz
  let v (i : M) (mi : r i J) : Vector k (basis i) := ⟨y i,obj i (sub _ mi) ▸ my mi⟩
  let x (i : M) := project k (basis i) (K i) (y i)
  have cx : h.ClassMap x := project_class k cb cK cy
  have mx {i : M} (mi : r i J) : r (x i) (T.obj b i) := (obj i (sub _ mi)).symm ▸ project_mem k (K i) (v i mi).2
  have xs {i : M} (mi : r i J) := support_project_subset k (K i) (v i mi)
  let err (i : M) := errorSet (h:=h) (basis i) (y i) (x i)
  have ce : h.ClassMap err := errorSet_class cb cy cx
  have sz {i : M} (mi : r i J) : k.naturals.HasSize (err i) (k.naturals.finiteCard (err i)) := by
    let w := projectLinear k (basis i) (K i) (v i mi)
    have eqn : support k (basis i) (v i mi-w).1 = err i := support_sub k (v i mi) w
    rw [← eqn]
    exact support_hasSize k (v i mi-w).2
  have bounds {i j : M} (mi : r i J) (mj : r j J) (ij : SubsetOf r i j) :
      CardLE h (err i) (errorSet (h:=h) (basis i) (y i) (T.res b i j (x j))) ∧
      CardLE h (errorSet (h:=h) (basis i) (y i) (T.res b i j (x j))) (err j) := by
    have mv := T.mem b mb i (sub _ mi) j (sub _ mj) ij (x j) (mx mj)
    let w : Vector k (basis i) := ⟨_,obj i (sub _ mi) ▸ mv⟩
    have compat : T.res b i j (y j)=y i := T.comp b mb i (sub _ mi) j (sub _ mj) A mA ij (above j mj) z mz
    exact ⟨CardLE.of_subset (projection_error_subset k (v i mi) w (closed i mi j mj ij _ (mx mj) (xs mj))),
      compat ▸ contract i (sub _ mi) j (sub _ mj) ij (y j) (my mj) _ (mx mj)⟩
  obtain ⟨a,ma,_,stable⟩ := k.naturals.exists_maximal_finiteCard ne ce (fun i mi => ⟨_,sz mi⟩) (SubsetOf r) seq
    (fun _ mi _ mj ij => (bounds mi mj ij).1.trans (bounds mi mj ij).2)
  have compat (i : M) (hi : r i (cone (h:=h) J a)) (j : M) (hj : r j (cone (h:=h) J a)) (ij : SubsetOf r i j) :
      T.res b i j (x j)=x i := by
    obtain ⟨mi,ai⟩ := mem_cone.1 hi
    obtain ⟨mj,aj⟩ := mem_cone.1 hj
    have eqn := (stable j mj aj).trans (stable i mi ai).symm
    have sj : CardLE h (err j) (err i) := cardLE_of_sameSize (eqn ▸ sz mj) (sz mi)
    let w : Vector k (basis i) := ⟨_,obj i (sub _ mi) ▸ T.mem b mb i (sub _ mi) j (sub _ mj) ij _ (mx mj)⟩
    exact congrArg Subtype.val (unique_projection k (v i mi) w (closed i mi j mj ij _ (mx mj) (xs mj)) ((bounds mi mj ij).2.trans sj))
  have cof := dir.cone_cofinal (h:=h) ma
  obtain ⟨s,hs,ev⟩ := (T.onSubset sub).extend mb dir cof cx (fun i mi => mx (cof.1 i mi)) compat
  refine ⟨s,hs,fun i mi => ?_⟩
  obtain ⟨j,mj,ij⟩ := cof.2 i mi
  rw [ev i mi j mj ij]
  exact closed i mi j (cof.1 _ mj) ij _ (mx (cof.1 _ mj)) (xs (cof.1 _ mj))

end
end Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
