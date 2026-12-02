import WvpCpc.GBC.CoherentEndSurjection
import WvpCpc.GBC.CoherentEndStabilization
import WvpCpc.GBC.GraphCompleteTest

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G X Y Z A B : Fields M}

theorem phi_exact (mG : RightModule h R G) (mX : RightModule h R X) (mY : RightModule h R Y) (mZ : RightModule h R Z) {j p : M}
    (E : ExactSequence h (R 0) X Y Z j p) (onto : Surjection h (phi (h:=h) R G Y 0) (phi (h:=h) R G Z 0) (post (h:=h) R G Y p)) :
    ExactSequence h (ring (h:=h) R G 0) (phi (h:=h) R G X) (phi (h:=h) R G Y) (phi (h:=h) R G Z) (post (h:=h) R G X j) (post (h:=h) R G Y p) := by
  refine ⟨post_linear mG mX mY E.left,post_linear mG mY mZ E.right,?_,onto.onto,?_⟩
  · intro f mf g mg eq
    have F := mem_homs.1 mf
    have K := mem_homs.1 mg
    have e := (post_value F).symm.trans (eq.trans (post_value K))
    apply h.function_ext F.func K.func
    intro x mx
    exact E.injective _ (h.value_mem F.func mx) _ (h.value_mem K.func mx) ((h.compose_value F.func mx).symm.trans
      ((congrArg (h.value · x) e).trans (h.compose_value K.func mx)))
  · intro f mf
    have F := mem_homs.1 mf
    constructor
    · intro ef
      obtain ⟨k,⟨K,ek⟩,_⟩ := Linear.factor_of_range mG mX F E.left ⟨E.left.func,E.injective⟩ (fun x mx =>
        (E.exact _ (h.value_mem F.func mx)).1 ((h.compose_value F.func mx).symm.trans
          ((congrArg (h.value · x) ((post_value F).symm.trans ef)).trans (constantMap_value h _ mx))))
      exact ⟨k,mem_homs.2 K,(post_value K).trans ek⟩
    · rintro ⟨k,mk,ek⟩
      have K := mem_homs.1 mk
      apply (post_value F).trans
      apply h.function_ext (h.compose_function F.func E.right.func) (zero_linear h mG mZ).func
      intro x mx
      apply (h.compose_value F.func mx).trans
      apply Eq.trans _ (constantMap_value h _ mx).symm
      exact (E.exact _ (h.value_mem F.func mx)).2 ⟨_,h.value_mem K.func mx,(h.compose_value K.func mx).symm.trans ((congrArg (h.value · x) ((post_value K).symm.trans ek)))⟩

theorem product_exact (mX : RightModule h R X) (mY : RightModule h R Y) (mG : RightModule h R G)
    (P : Product (h:=h) R X G) (Q : Product (h:=h) R Y G) {i p : M} (E : ExactSequence h (R 0) X Y Z i p) :
    ∃ l q, ExactSequence h (R 0) P.obj Q.obj Z l q := by
  let e : Coded mX mY := ⟨i,E.left⟩
  let L := Coded.pair Q (e.comp (Coded.fst P mX)) (Coded.snd P mG)
  have π := Linear.compose h Q.module Q.fst_linear E.right
  have fst {u : M} (mu : r u (P.obj 0)) : h.value Q.fst (h.value L.code u)=h.value i (h.value P.fst u) :=
    congrArg Subtype.val ((Coded.eval_pair_fst Q _ _ (⟨u,mu⟩ : P.module.toAdditive.Element)).trans (Coded.eval_comp e (Coded.fst P mX) _))
  have snd {u : M} (mu : r u (P.obj 0)) : h.value Q.snd (h.value L.code u)=h.value P.snd u :=
    congrArg Subtype.val (Coded.eval_pair_snd Q (e.comp (Coded.fst P mX)) (Coded.snd P mG) (⟨u,mu⟩ : P.module.toAdditive.Element))
  refine ⟨L.code,_,L.linear,π,?_,?_,?_⟩
  · intro x mx y my eq
    exact P.point_ext mx my (E.injective _ (h.value_mem P.fst_linear.func mx) _ (h.value_mem P.fst_linear.func my)
      ((fst mx).symm.trans ((congrArg (h.value Q.fst) eq).trans (fst my)))) ((snd mx).symm.trans ((congrArg (h.value Q.snd) eq).trans (snd my)))
  · intro z mz
    obtain ⟨y,my,ey⟩ := E.surjective z mz
    obtain ⟨v,⟨mv,ev,_⟩,_⟩ := Q.point y my _ mG.zero_mem
    exact ⟨v,mv,(h.compose_value Q.fst_linear.func mv).trans ((congrArg (h.value p) ev).trans ey)⟩
  · intro y my
    rw [h.compose_value Q.fst_linear.func my,E.exact _ (h.value_mem Q.fst_linear.func my)]
    constructor
    · rintro ⟨x,mx,ex⟩
      obtain ⟨v,⟨mv,ev,et⟩,_⟩ := P.point x mx _ (h.value_mem Q.snd_linear.func my)
      exact ⟨v,mv,Q.point_ext (h.value_mem L.linear.func mv) my ((fst mv).trans ((congrArg (h.value i) ev).trans ex)) ((snd mv).trans et)⟩
    · rintro ⟨v,mv,rfl⟩
      exact ⟨_,h.value_mem P.fst_linear.func mv,(fst mv).symm⟩

theorem exact_iso (mA : RightModule h R A) (mB : RightModule h R B)
    {j p a b c d : M} (E : ExactSequence h (R 0) X Y Z j p)
    (aL : Linear h (R 0) X A a) (bL : Linear h (R 0) A X b) (cL : Linear h (R 0) Y B c) (dL : Linear h (R 0) B Y d)
    (ba : h.compose b a=h.identity (A 0)) (ab : h.compose a b=h.identity (X 0))
    (dc : h.compose d c=h.identity (B 0)) (cd : h.compose c d=h.identity (Y 0)) :
    ExactSequence h (R 0) A B Z (h.compose (h.compose b j) c) (h.compose d p) := by
  have inv {U V : Fields M} {f g : M} (F : Linear h (R 0) U V f) (eq : h.compose f g=h.identity (U 0)) {x : M} (mx : r x (U 0)) :=
    (h.compose_value F.func mx).symm.trans ((congrArg (h.value · x) eq).trans (h.identity_value mx))
  let L := Linear.compose h mA (Linear.compose h mA bL E.left) cL
  let Q := Linear.compose h mB dL E.right
  have vL {x : M} (mx : r x (A 0)) : h.value _ x=h.value c (h.value j (h.value b x)) :=
    (h.compose_value (h.compose_function bL.func E.left.func) mx).trans (congrArg (h.value c) (h.compose_value bL.func mx))
  refine ⟨L,Q,?_,?_,?_⟩
  · intro x mx y my eq
    have e := (vL mx).symm.trans (eq.trans (vL my))
    have bx := h.value_mem bL.func mx
    have by' := h.value_mem bL.func my
    have ex := (inv cL cd (h.value_mem E.left.func bx)).symm.trans ((congrArg (h.value d) e).trans (inv cL cd (h.value_mem E.left.func by')))
    exact (inv bL ba mx).symm.trans ((congrArg (h.value a) (E.injective _ bx _ by' ex)).trans (inv bL ba my))
  · intro z mz
    obtain ⟨y,my,ey⟩ := E.surjective z mz
    have mc := h.value_mem cL.func my
    exact ⟨_,mc,(h.compose_value dL.func mc).trans ((congrArg (h.value p) (inv cL cd my)).trans ey)⟩
  · intro y my
    have md := h.value_mem dL.func my
    rw [h.compose_value dL.func my,E.exact _ md]
    constructor
    · rintro ⟨x,mx,ex⟩
      have ma := h.value_mem aL.func mx
      exact ⟨_,ma,(vL ma).trans ((congrArg (fun t=> h.value c (h.value j t)) (inv aL ab mx)).trans ((congrArg (h.value c) ex).trans (inv dL dc my)))⟩
    · rintro ⟨a,ma,eq⟩
      have mb := h.value_mem bL.func ma
      have e := eq.symm.trans (vL ma)
      exact ⟨_,mb,(inv cL cd (h.value_mem E.left.func mb)).symm.trans (congrArg (h.value d) e.symm)⟩

end
end Cotorsion.GBC.InternalModule.CoherentEnd
