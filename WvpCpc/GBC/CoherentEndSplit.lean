import WvpCpc.GBC.CoherentEndExact
import WvpCpc.GBC.InjectiveModules

namespace Cotorsion.GBC.InternalModule.CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X Y Z K L : Fields M}
noncomputable section

theorem retraction_of_section (A : RightModule h R X) (B : RightModule h R Y) (C : RightModule h R Z) {j p s : M}
    (E : ExactSequence h (R 0) X Y Z j p) (T : Linear h (R 0) Z Y s) (right : ∀ z, r z (Z 0) → h.value p (h.value s z)=z) :
    ∃ t, Linear h (R 0) Y X t ∧ ∀ x, r x (X 0) → h.value t (h.value j x)=x := by
  let J : Coded A B := ⟨j,E.left⟩
  let P : Coded B C := ⟨p,E.right⟩
  let U : Coded C B := ⟨s,T⟩
  let F := (Coded.id B).plus (U.comp P).neg
  have sec (x : C.toAdditive.Element) : P.eval (U.eval x)=x := Subtype.ext (right x.1 x.2)
  have pj (x : A.toAdditive.Element) : P.eval (J.eval x)=0 := Subtype.ext ((E.exact _ (J.eval x).2).2 ⟨_,x.2,rfl⟩)
  have pf (x : B.toAdditive.Element) : P.eval (F.eval x)=0 := by simp only [F,Coded.eval_plus,Coded.eval_id,Coded.eval_neg,Coded.eval_comp,map_add,map_neg,sec,add_neg_cancel]
  obtain ⟨t,⟨lin,et⟩,_⟩ := Linear.factor_of_range B A F.linear E.left ⟨E.left.func,E.injective⟩ (fun x mx =>
    (E.exact _ (h.value_mem F.linear.func mx)).1 (congrArg Subtype.val (pf ⟨x,mx⟩)))
  refine ⟨t,lin,fun x mx => ?_⟩
  let v : A.toAdditive.Element := ⟨x,mx⟩
  have same : F.eval (J.eval v)=J.eval v := by simp only [F,Coded.eval_plus,Coded.eval_id,Coded.eval_neg,Coded.eval_comp,pj,map_zero,neg_zero,add_zero]
  apply E.injective _ (h.value_mem lin.func (h.value_mem E.left.func mx)) x mx
  exact (h.compose_value lin.func (h.value_mem E.left.func mx)).symm.trans ((congrArg (h.value · (h.value j x)) et).trans (congrArg Subtype.val same))

theorem exact_change_ends (mK : RightModule h R K) (mY : RightModule h R Y) (mZ : RightModule h R Z) (mL : RightModule h R L)
    {j p a b : M} (E : ExactSequence h (R 0) X Y Z j p) (i : Linear h (R 0) K X a) (u : Linear h (R 0) Z L b)
    (onec : ∀ x, r x (K 0) → ∀ y, r y (K 0) → h.value a x=h.value a y → x=y)
    (onto : ∀ x, r x (X 0) → ∃ z, r z (K 0) ∧ h.value a z=x)
    (oneu : ∀ x, r x (Z 0) → ∀ y, r y (Z 0) → h.value b x=h.value b y → x=y)
    (ontu : ∀ x, r x (L 0) → ∃ z, r z (Z 0) ∧ h.value b z=x) :
    ExactSequence h (R 0) K Y L (h.compose a j) (h.compose p b) := by
  refine ⟨Linear.compose h mK i E.left,Linear.compose h mY E.right u,?_,?_,?_⟩
  · intro x mx y my e
    exact onec _ mx _ my (E.injective _ (h.value_mem i.func mx) _ (h.value_mem i.func my) ((h.compose_value i.func mx).symm.trans (e.trans (h.compose_value i.func my))))
  · intro x mx
    obtain ⟨z,mz,ez⟩ := ontu x mx
    obtain ⟨y,my,ey⟩ := E.surjective z mz
    exact ⟨_,my,(h.compose_value E.right.func my).trans ((congrArg (h.value b) ey).trans ez)⟩
  · intro y my
    rw [h.compose_value E.right.func my]
    constructor
    · intro e
      obtain ⟨x,mx,ex⟩ := (E.exact y my).1 (oneu _ (h.value_mem E.right.func my) _ mZ.zero_mem (e.trans (u.map_zero h mZ mL).symm))
      obtain ⟨k,mk,ek⟩ := onto x mx
      exact ⟨_,mk,(h.compose_value i.func mk).trans ((congrArg (h.value j) ek).trans ex)⟩
    · rintro ⟨k,mk,ek⟩
      exact (congrArg (h.value b) ((E.exact y my).2 ⟨_,h.value_mem i.func mk,(h.compose_value i.func mk).symm.trans ek⟩)).trans (u.map_zero h mZ mL)

end
end Cotorsion.GBC.InternalModule.CoherentEnd
