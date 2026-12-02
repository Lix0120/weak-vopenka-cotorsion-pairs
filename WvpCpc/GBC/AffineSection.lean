import WvpCpc.GBC.AllowedRestrictions

namespace Cotorsion.GBC.BoundedGraph.Charts.Translations
open Wilson Wilson.DirectedSet InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {H I S : M} {D : Charts (h := h) H I S} {F : Presheaf h} {k : Coefficients h} {z : M}
variable (T : D.Translations F k z) (sub : SubsetOf r S (objects h I)) (gH : IsGraph r H)
local notation "J" => smallSubsets h H I
local notation "B" => D.reducedBasis F z
noncomputable section

def affineValue (i j x : M) := h.bin (FreeModule.add k (B i)) (h.value (D.push F k z i j) x) (T.shift i j)

theorem affineValue_class {i j x : M → M} (ci : h.ClassMap i) (cj : h.ClassMap j) (cx : h.ClassMap x) :
    h.ClassMap (fun p => T.affineValue (i p) (j p) (x p)) :=
  (((ci.comp h (D.reducedBasis_class F z)).comp h (add_class k)).apply h ((D.push_class F k z ci cj).apply h cx)).apply h (T.shift_class ci cj)

include sub gH in
/-- A compatible family in the affine system of §2, under the coloring hypothesis. -/
theorem affine_section (mz : r z (F.obj H)) (ne : ∃ i, r i J) (dir : Directed (r := r) J)
    (bounded : BoundedSubadditive k.naturals J) (zero : D.LinearSectionsZero F k z)
    (binary : ∀ u, r u k.carrier → u=k.zero ∨ u=k.one) :
    ∃ f, IsFunction r J (h.range f) f ∧ (∀ i, r i J → r (h.value f i) (coefficients k (B i))) ∧
      ∀ i, r i J → ∀ j, r j J → SubsetOf r i j →
        h.bin (FreeModule.add k (B i)) (h.value (D.push F k z i j) (h.value f j)) (T.shift i j) = h.value f i := by
  let pull := T.affineValue
  have comp (i : M) (hi : r i J) (j : M) (hj : r j J) (l : M) (hl : r l J)
      (ij : SubsetOf r i j) (jl : SubsetOf r j l) (x : M) (mx : r x (T.allowed l)) : pull i j (pull j l x) = pull i l x := by
    let v : Vector k (B l) := ⟨x,(T.mem_allowed.1 mx).1⟩
    apply congrArg Subtype.val (show T.affineMap sub gH hi hj ij (T.affineMap sub gH hj hl jl v) =
      T.affineMap sub gH hi hl (fun t mt => jl t (ij t mt)) v from ?_)
    simp only [affineMap,map_add,D.pushMap_comp F k z sub gH mz hi hj hl ij jl,T.vector_comp sub gH hi hj hl ij jl,add_assoc]
  obtain ⟨f,ff,values,eq⟩ := finite_inverse_limit k.naturals ne dir T.allowed_class
    (T.affineValue_class (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second)
    (fun _ hi => T.allowed_nonempty sub gH mz hi dir bounded zero)
    (fun _ hi => by obtain ⟨n,hn,w,_,onto⟩ := T.allowed_finite sub gH mz hi dir bounded binary; exact ⟨n,hn,w,onto⟩)
    (fun _ hi _ hj ij x mx => T.res_allowed sub gH hi hj ij ⟨x,(T.mem_allowed.1 mx).1⟩ mx) comp
  exact ⟨f,h.IsFunction_of_values ff (fun i hi => h.mem_range.2 ⟨i,h.entry_value ff hi⟩),fun i hi => (T.mem_allowed.1 (values i hi)).1,eq⟩

end
end Cotorsion.GBC.BoundedGraph.Charts.Translations
