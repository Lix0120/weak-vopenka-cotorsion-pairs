import WvpCpc.Precover.AffineBasis
import Mathlib.Algebra.Module.Submodule.Ker

namespace Cotorsion
open Function
universe u v
noncomputable section

namespace Augmentation
variable {X : Type*} (g : X)

abbrev V (X : Type*) := X →₀ ZMod 2

def aug (X : Type*) : V X →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun _ => LinearMap.id

@[simp] theorem aug_single (x : X) (c : ZMod 2) : aug X (Finsupp.single x c) = c := by
  rw [aug,Finsupp.lsum_single]; rfl

/-- Each basis element for the kernel gives a difference of two basis elements. -/
def embed : V {x // x ≠ g} →ₗ[ZMod 2] V X :=
  Finsupp.lsum (ZMod 2) fun x => Finsupp.lsingle x.val - Finsupp.lsingle g

theorem embed_single (x : {x // x ≠ g}) (c : ZMod 2) :
    embed g (Finsupp.single x c) = Finsupp.single x.val c - Finsupp.single g c := by
  rw [embed,Finsupp.lsum_single]; rfl

/-- The coefficients at all points different from the distinguished point. -/
def coordinates : V X →ₗ[ZMod 2] V {x // x ≠ g} := by
  classical
  exact Finsupp.lsum (ZMod 2) fun x => if h : x ≠ g then Finsupp.lsingle ⟨x,h⟩ else 0

theorem coordinates_single (x : X) (c : ZMod 2) [Decidable (x ≠ g)] :
    coordinates g (Finsupp.single x c) = if h : x ≠ g then Finsupp.single ⟨x,h⟩ c else 0 := by
  classical
  rw [coordinates,Finsupp.lsum_single]
  split_ifs <;> rfl

@[simp] theorem coordinates_embed (x : V {x // x ≠ g}) : coordinates g (embed g x) = x := by
  classical
  have e : (coordinates g).comp (embed g) = LinearMap.id := by
    apply Finsupp.lhom_ext
    rintro ⟨a,h⟩ c
    simp [embed_single,coordinates_single,h]
  exact DFunLike.congr_fun e x

theorem embed_coordinates (x : V X) :
    embed g (coordinates g x) = x - Finsupp.single g (aug X x) := by
  classical
  have e : (embed g).comp (coordinates g) = LinearMap.id - (Finsupp.lsingle g).comp (aug X) := by
    apply Finsupp.lhom_ext
    intro a c
    by_cases h : a = g
    · subst a; simp [coordinates_single]
    · simp [coordinates_single,embed_single,h]
  exact DFunLike.congr_fun e x

@[simp] theorem aug_embed (x : V {x // x ≠ g}) : aug X (embed g x) = 0 := by
  have e : (aug X).comp (embed g) = 0 := by
    apply Finsupp.lhom_ext
    intro a c
    simp [embed_single]
  exact DFunLike.congr_fun e x

def kernelEquiv : V {x // x ≠ g} ≃ₗ[ZMod 2] LinearMap.ker (aug X) :=
  LinearEquiv.ofLinear ((embed g).codRestrict _ (aug_embed g)) ((coordinates g).comp (LinearMap.ker (aug X)).subtype)
    (LinearMap.ext fun x => Subtype.ext (by
      change embed g (coordinates g x.val) = x.val
      rw [embed_coordinates,show aug X x.val = 0 from x.prop,Finsupp.single_zero,sub_zero]))
    (LinearMap.ext (coordinates_embed g))

end Augmentation

namespace InverseSets
open Augmentation
variable {D : Type u} [SemilatticeSup D] (U : InverseSets.{u,v} D) (g : U.Sections)

/-- The pointed restrictions on the bases of the augmentation kernels. -/
def pointedBasis : PointedBasis.{u,v} D := by
  classical
  exact {
    B := fun i => {x : U.obj i // x ≠ g.val i}
    point := fun {i _} h x => if e : U.res h x.val ≠ g.val i then some ⟨U.res h x.val,e⟩ else none
    point_self := fun i x => by dsimp; simp [U.res_self,x.prop]
    point_comp := fun {i j k} h f x => by
      dsimp
      by_cases e : U.res f x.val = g.val j
      · have he : U.res (h.trans f) x.val = g.val i := by rw [← U.res_comp h f,e,g.prop i j h]
        simp [e,he]
      · simp [e,U.res_comp] }

theorem point_eq_some {i j : D} (h : i ≤ j) (x : (U.pointedBasis g).B j) (y : (U.pointedBasis g).B i) :
    (U.pointedBasis g).point h x = some y ↔ U.res h x.val = y.val := by
  classical
  change (if e : U.res h x.val ≠ g.val i then some ⟨U.res h x.val,e⟩ else none) = some y ↔ _
  split_ifs with he
  · rw [Option.some.injEq]; constructor
    · exact congrArg Subtype.val
    · intro e; apply Subtype.ext; exact e
  · simp only [reduceCtorEq,false_iff]; exact fun e => y.prop (e ▸ not_ne_iff.mp he)

def vectorRes {i j : D} (h : i ≤ j) : V (U.obj j) →ₗ[ZMod 2] V (U.obj i) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (U.res h)

@[simp] theorem vectorRes_single {i j : D} (h : i ≤ j) (b : U.obj j) (c : ZMod 2) :
    U.vectorRes h (Finsupp.single b c) = Finsupp.single (U.res h b) c := by simp [vectorRes]

theorem embed_push {i j : D} (h : i ≤ j) (x : (U.pointedBasis g).Vec j) :
    embed (g.val i) ((U.pointedBasis g).push h x) = U.vectorRes h (embed (g.val j) x) := by
  classical
  have e : (embed (g.val i)).comp ((U.pointedBasis g).push h) =
      (U.vectorRes h).comp (embed (g.val j)) := by
    apply Finsupp.lhom_ext
    intro b c
    change embed (g.val i) ((U.pointedBasis g).push h (Finsupp.single b c)) = U.vectorRes h (embed (g.val j) (Finsupp.single b c))
    refine (congrArg (embed (g.val i)) ((U.pointedBasis g).push_single h b c)).trans ?_
    rw [embed_single,map_sub,vectorRes_single,vectorRes_single,g.prop i j h]
    by_cases hb : U.res h b.val = g.val i
    · have hn : (U.pointedBasis g).point h b = none := by simp [pointedBasis,hb]
      simp [hn,hb]
    · let y : (U.pointedBasis g).B i := ⟨U.res h b.val,hb⟩
      rw [(U.point_eq_some g h b y).2 rfl]
      exact embed_single _ _ _
  exact DFunLike.congr_fun e x

theorem coordinates_vectorRes {i j : D} (h : i ≤ j) (x : Augmentation.V (U.obj j)) :
    coordinates (g.val i) (U.vectorRes h x) = (U.pointedBasis g).push h (coordinates (g.val j) x) := by
  classical
  have e : (coordinates (g.val i)).comp (U.vectorRes h) =
      ((U.pointedBasis g).push h).comp (coordinates (g.val j)) := by
    apply Finsupp.lhom_ext
    intro b c
    change coordinates (g.val i) (U.vectorRes h (Finsupp.single b c)) = (U.pointedBasis g).push h (coordinates (g.val j) (Finsupp.single b c))
    by_cases hb : b = g.val j
    · subst b
      simp [coordinates_single,g.prop]
    · let b' : (U.pointedBasis g).B j := ⟨b,hb⟩
      rw [vectorRes_single,coordinates_single _ b,dif_pos hb,(U.pointedBasis g).push_single h b' c]
      change coordinates (g.val i) (Finsupp.single (U.res h b) c) =
        ((U.pointedBasis g).point h b').elim 0 _
      by_cases hy : U.res h b = g.val i
      · have hn : (U.pointedBasis g).point h b' = none := by simp [pointedBasis,b',hy]
        simp [hn,hy,coordinates_single]
      · let y : (U.pointedBasis g).B i := ⟨U.res h b,hy⟩
        rw [(U.point_eq_some g h b' y).2 rfl]
        simp [coordinates_single,hy,y]
  exact DFunLike.congr_fun e x

end InverseSets
end
end Cotorsion
