import WvpCpc.Tower.Kernels
import WvpCpc.Transfer.Presentation

namespace Cotorsion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Order
universe u
noncomputable section
variable {S : Type u} [Ring S] {P : Ordinal.{u} → ModuleCat.{u} S}
  (T : InverseSystem S (fun i => ↥(P i)))

private abbrev bond {i j : Ordinal.{u}} (h : i ≤ j) : P j ⟶ P i := ModuleCat.ofHom (T.map h)

private theorem bond_comp {i j k : Ordinal.{u}} (h : i ≤ j) (l : j ≤ k) :
    bond T l ≫ bond T h = bond T (h.trans l) := ModuleCat.hom_ext (T.map_comp h l)

private theorem bond_self (i : Ordinal.{u}) : bond T (le_refl i) = 𝟙 _ := ModuleCat.hom_ext (T.map_self i)

private theorem hom_ext_limit {Q : ModuleCat.{u} S} {l : Ordinal.{u}} (hc : Function.Injective (T.toLimit l))
    (f g : Q ⟶ P l) (h : ∀ i : Set.Iio l, f ≫ bond T i.prop.le = g ≫ bond T i.prop.le) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply hc
  exact Subtype.ext (funext fun i => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h i)) x)

private theorem hom_to_limit {Q : ModuleCat.{u} S} {l : Ordinal.{u}} (hc : Function.Bijective (T.toLimit l))
    (g : (i : Set.Iio l) → Q ⟶ P i.val)
    (hg : ∀ (i j : Set.Iio l) (h : i.val ≤ j.val), g j ≫ bond T h = g i) :
    ∃ z : Q ⟶ P l, ∀ i : Set.Iio l, z ≫ bond T i.prop.le = g i := by
  obtain ⟨G,hG,_⟩ := T.existsUnique_limitLift (fun i => (g i).hom) (fun i j h => congrArg ModuleCat.Hom.hom (hg i j h))
  let e := LinearEquiv.ofBijective (T.toLimit l) hc
  let z := e.symm.toLinearMap.comp G
  refine ⟨ModuleCat.ofHom z,fun i => ModuleCat.hom_ext (LinearMap.ext (fun x => ?_))⟩
  have hz : T.toLimit l (z x) = G x := e.apply_symm_apply _
  exact (congrArg (fun y : T.limit l => y.val i) hz).trans (DFunLike.congr_fun (hG i) x)

private theorem presentation_tower
    (cont : ∀ i, IsSuccLimit i → Function.Bijective (T.toLimit i))
    (E : ShortComplex (ModuleCat.{u} S)) [Projective E.X₂] (he : E.ShortExact)
    (hstep : ∀ i, ∃ (K : ModuleCat.{u} S) (j : K ⟶ P (succ i)) (w : j ≫ bond T (le_succ i) = 0),
      ExtOrth E.X₃ K ∧ (ShortComplex.mk j _ w).ShortExact)
    (η : Ordinal.{u}) (b : E.X₁ ⟶ P η) (bzero : b ≫ bond T (Ordinal.zero_le η) = 0) :
    ∃ g : E.X₂ ⟶ P η, E.f ≫ g = b ∧ g ≫ bond T (Ordinal.zero_le η) = 0 := by
  classical
  let V (i : Set.Iic η) := E.X₂ ⟶ P i.val
  let good (i : Set.Iic η) (prev : ∀ k : Set.Iic η, k < i → V k) (g : V i) : Prop :=
    E.f ≫ g = b ≫ bond T i.prop ∧ g ≫ bond T (Ordinal.zero_le i.val) = 0 ∧
      ∀ (k : Set.Iic η) (hk : k < i), g ≫ bond T (show k.val ≤ i.val from hk.le) = prev k hk
  let step (i : Set.Iic η) (prev : ∀ k, k < i → V k) := Classical.epsilon (good i prev)
  let g : ∀ i, V i := wellFounded_lt.fix step
  have rec (i : Set.Iic η) : g i = step i (fun k _ => g k) := WellFounded.fix_eq _ _ _
  have valid (i : Set.Iic η) : good i (fun k _ => g k) (g i) := by
    induction i using (wellFounded_lt (α := Set.Iic η)).induction with
    | h i ih =>
      rw [rec i]
      apply Classical.epsilon_spec
      obtain ⟨i,hi⟩ := i
      rcases isMin_or_mem_range_succ_or_isSuccLimit i with h0 | ⟨j,rfl⟩ | hl
      · obtain rfl : i = 0 := isMin_iff_eq_bot.mp h0
        refine ⟨0,?_,zero_comp,fun k hk => ?_⟩
        · exact (comp_zero).trans bzero.symm
        · exact (not_lt_of_ge (Ordinal.zero_le k.val) hk).elim
      · let t : Set.Iic η := ⟨j,(le_succ j).trans hi⟩
        have ht : t < (⟨succ j,hi⟩ : Set.Iic η) := lt_succ j
        obtain ⟨K,m,wm,hK,hs⟩ := hstep j
        let F := ShortComplex.mk m (bond T (le_succ j)) wm
        have square : (b ≫ bond T hi) ≫ F.g = E.f ≫ g t := by
          rw [(ih t ht).1,assoc,bond_comp]
        obtain ⟨v,hv,lv⟩ := hK.lift_presentation E F he hs (g t) (b ≫ bond T hi) square
        change v ≫ bond T (le_succ j) = g t at lv
        refine ⟨v,hv,?_,?_⟩
        · rw [← bond_comp T (Ordinal.zero_le j) (le_succ j),← assoc,lv]
          exact (ih t ht).2.1
        · intro k hk
          have hkj : k.val ≤ j := lt_succ_iff.mp hk
          rcases hkj.lt_or_eq with hlt | heq
          · rw [← bond_comp T hkj (le_succ j),← assoc,lv]
            exact (ih t ht).2.2 k hlt
          · exact (show k = t from Subtype.ext heq) ▸ lv
      · let ix (k : Set.Iio i) : Set.Iic η := ⟨k.val,(show k.val < i from k.prop).le.trans hi⟩
        have hki (k : Set.Iio i) : ix k < (⟨i,hi⟩ : Set.Iic η) := k.prop
        have compat (k l : Set.Iio i) (hkl : k.val ≤ l.val) :
            g (ix l) ≫ bond T hkl = g (ix k) := by
          rcases hkl.lt_or_eq with h | he
          · exact (ih (ix l) (hki l)).2.2 (ix k) h
          · obtain rfl : k = l := Subtype.ext he
            rw [bond_self,comp_id]
        obtain ⟨v,hv⟩ := hom_to_limit T (cont i hl) (fun k => g (ix k)) compat
        refine ⟨v,hom_ext_limit T (cont i hl).injective _ _ (fun k => ?_),?_,fun k hk => hv ⟨k.val,hk⟩⟩
        · rw [assoc,hv,assoc,bond_comp]
          exact (ih (ix k) (hki k)).1
        · let z : Set.Iio i := ⟨0,hl.bot_lt⟩
          have hz := (ih (ix z) (hki z)).2.1
          change g (ix z) ≫ bond T (le_refl 0) = 0 at hz
          rw [bond_self,comp_id] at hz
          exact (hv z).trans hz
  let top : Set.Iic η := ⟨η,le_refl η⟩
  obtain ⟨hboundary,hzero,_⟩ := valid top
  refine ⟨g top,?_,hzero⟩
  change E.f ≫ g top = b ≫ bond T (le_refl η) at hboundary
  simpa only [bond_self,comp_id] using hboundary

/-- The dual Eklof lemma for the kernels of a continuous tower.
A map from the kernel of a projective presentation extends at each successor
by orthogonality to the successor kernel and at each limit by continuity. -/
theorem kernelClass_of_continuous_tower {A B : ModuleCat.{u} S → Prop}
    (cont : ∀ γ, IsSuccLimit γ → Function.Bijective (T.toLimit γ))
    (hAB : IsCotorsionPair A B)
    (hstep : ∀ i, ∃ (K : ModuleCat.{u} S) (j : K ⟶ P (succ i))
      (w : j ≫ ModuleCat.ofHom (T.map (le_succ i)) = 0), B K ∧ (ShortComplex.mk j _ w).ShortExact)
    (η : Ordinal.{u}) : B (ModuleCat.of S (LinearMap.ker (T.map (Ordinal.zero_le η)))) := by
  apply (hAB.right_iff _).mpr
  intro X hX
  let q := Projective.π X
  let E := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  haveI : Projective E.X₂ := inferInstanceAs (Projective (Projective.over X))
  have he : E.ShortExact := ShortComplex.ShortExact.mk'
    (E.exact_of_f_is_kernel (kernelIsKernel q)) (inferInstanceAs (Mono (kernel.ι q))) (inferInstanceAs (Epi q))
  apply ExtOrth.of_extends E he
  let K := LinearMap.ker (T.map (Ordinal.zero_le η))
  let inc : ModuleCat.of S K ⟶ P η := ModuleCat.ofHom K.subtype
  have iz : inc ≫ bond T (Ordinal.zero_le η) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext (fun x => x.prop))
  intro f
  obtain ⟨g,hg,hz⟩ := presentation_tower T cont E he (fun i => by
    obtain ⟨L,j,w,hL,hs⟩ := hstep i
    exact ⟨L,j,w,(hAB.left_iff X).mp hX L hL,hs⟩) η (f ≫ inc) (by rw [assoc,iz,comp_zero])
  let r := g.hom.codRestrict K (fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hz) x)
  refine ⟨ModuleCat.ofHom r,ModuleCat.hom_ext (LinearMap.ext (fun x => Subtype.ext ?_))⟩
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) x

/-- Every projection of a continuous ordinal tower with surjective successor maps is onto. -/
theorem bonding_surjective
    (cont : ∀ γ, IsSuccLimit γ → Function.Bijective (T.toLimit γ))
    (hs : ∀ i, Function.Surjective (T.map (le_succ i))) {α β : Ordinal.{u}} (h : α ≤ β) :
    Function.Surjective (T.map h) := by
  let U : InverseSystem S (fun i : Set.Iic β => ↥(P i.val)) :=
    { map := fun h => T.map h, map_self := fun i => T.map_self i.val, map_comp := fun h k => T.map_comp h k }
  have hc (i : Set.Iic β) (hi : IsSuccLimit i.val) : Function.Bijective (U.toLimit i) := by
    let ix (k : Set.Iio i.val) : Set.Iio i := ⟨⟨k.val,(show k.val < i.val from k.prop).le.trans i.prop⟩,k.prop⟩
    constructor
    · intro x y he
      apply (cont i.val hi).injective
      exact Subtype.ext (funext fun k => congrArg (fun v : U.limit i => v.val (ix k)) he)
    · intro z
      let v : T.limit i.val := ⟨fun k => z.val (ix k),fun k l h => z.prop (ix k) (ix l) h⟩
      obtain ⟨x,hx⟩ := (cont i.val hi).surjective v
      exact ⟨x,Subtype.ext (funext fun k => congrArg (fun v : T.limit i.val => v.val ⟨k.val.val,k.prop⟩) hx)⟩
  exact U.surjective hc (fun i _ => hs i.val) (α := ⟨α,h⟩) (β := ⟨β,le_refl β⟩) h

end
end Cotorsion
