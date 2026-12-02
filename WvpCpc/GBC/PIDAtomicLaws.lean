import WvpCpc.GBC.PIDSubsetNames

namespace Cotorsion.GBC.ForcingOrder
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

abbrev ForcesEq (a b p : M) := P.atomicEquality.eq a b p

theorem allClass {K : M → M → Prop} (cl : {i | K (h.first i) (h.second i)} ∈ classes) :
    {x | ∀ y, K x y} ∈ classes := by simpa only [Set.mem_setOf_eq,h.first_pair,h.second_pair] using h.all_pairs_class cl

theorem name_induction {F : M → Prop} (cl : {a | F a} ∈ classes)
    (step : ∀ a, (∀ x s, r (h.opair x s) a → F x) → F a) : ∀ a, F a := by
  classical
  obtain ⟨V⟩ := rankData_exists h
  let B := {i | ∃ x, V.rank x=i ∧ ¬F x}
  have cB : B ∈ classes := h.exists_class (h.class_conj ((h.classMap_second.comp h V.rank_class).equalizer h h.classMap_first)
    (h.class_neg (h.classMap_second.preimage h cl)))
  intro a
  by_contra fail
  obtain ⟨k,⟨b,ek,fb⟩,lower⟩ := h.class_foundation cB ⟨_,⟨a,rfl,fail⟩⟩
  apply fb (step _ ?_)
  intro x s entry
  by_contra fe
  have L : r (V.rank x) (V.rank (h.upair x x)) := V.rank_mem (h.mem_upair.2 (Or.inl rfl))
  have R : r (V.rank (h.upair x x)) (V.rank (h.opair x s)) := V.rank_mem (h.mem_upair.2 (Or.inl rfl))
  exact lower (V.rank x) (ek ▸ (V.ordinal b).1 _ (V.rank_mem entry) _ ((V.ordinal _).1 _ R _ L)) ⟨x,rfl,fe⟩

theorem forcesEq_mono {a b p q : M} (mp : r p P.carrier) (mq : r q P.carrier) (qp : P.Le q p)
    (eq : P.ForcesEq a b p) : P.ForcesEq a b q := by
  obtain ⟨ab,ba⟩ := (P.atomicEquality.unfold_eq a b p mp).1 eq
  apply (P.atomicEquality.unfold_eq a b q mq).2
  exact ⟨fun x s z e ms mz zq zs => ab x s z e ms mz (P.trans z mz q mq p mp zq qp) zs,
    fun x s z e ms mz zq zs => ba x s z e ms mz (P.trans z mz q mq p mp zq qp) zs⟩

theorem forcesEq_of_dense {a b p : M} (mp : r p P.carrier) (dense : ∀ q, r q P.carrier → P.Le q p →
    ∃ t, r t P.carrier ∧ P.Le t q ∧ P.ForcesEq a b t) : P.ForcesEq a b p := by
  apply (P.atomicEquality.unfold_eq a b p mp).2
  constructor <;> intro x s z mx ms mz zp zs <;> obtain ⟨t,mt,tz,eq⟩ := dense z mz zp
  · obtain ⟨u,mu,ut,hit⟩ := ((P.atomicEquality.unfold_eq _ _ _ mt).1 eq).1 x s t mx ms mt (P.refl _ mt) (P.trans _ mt _ mz _ ms tz zs)
    exact ⟨u,mu,P.trans _ mu _ mt _ mz ut tz,hit⟩
  · obtain ⟨u,mu,ut,hit⟩ := ((P.atomicEquality.unfold_eq _ _ _ mt).1 eq).2 x s t mx ms mt (P.refl _ mt) (P.trans _ mt _ mz _ ms tz zs)
    exact ⟨u,mu,P.trans _ mu _ mt _ mz ut tz,hit⟩

theorem forcesEq_refl (a p : M) (mp : r p P.carrier) : P.ForcesEq a a p := by
  refine name_induction (h:=h) (F:=fun v => ∀ p, r p P.carrier → P.ForcesEq v v p) ?_ ?_ a p mp
  · exact h.all_mem_class (h.classMap_const _) (P.atomicEquality.definable h.classMap_first h.classMap_first h.classMap_second)
  · intro v ih p mp
    apply (P.atomicEquality.unfold_eq _ _ _ mp).2
    constructor <;> intro x s z m ms mz _ zs <;> exact ⟨z,mz,P.refl _ mz,x,s,m,ms,zs,ih x s m z mz⟩

theorem forcesEq_symm {a b p : M} (mp : r p P.carrier) (ab : P.ForcesEq a b p) : P.ForcesEq b a p := by
  refine name_induction (h:=h) (F:=fun v => ∀ w p, r p P.carrier → P.ForcesEq v w p → P.ForcesEq w v p) ?_ ?_ a b p mp ab
  · apply allClass (h:=h)
    apply h.all_mem_class (h.classMap_const _)
    let x := h.classMap_first.comp h h.classMap_first
    let y := h.classMap_first.comp h h.classMap_second
    exact h.implication_class (P.atomicEquality.definable x y h.classMap_second) (P.atomicEquality.definable y x h.classMap_second)
  · intro v ih w z mz ew
    obtain ⟨vw,wv⟩ := (P.atomicEquality.unfold_eq _ _ _ mz).1 ew
    apply (P.atomicEquality.unfold_eq _ _ _ mz).2
    constructor
    · intro y q u e mq mu uz uq
      obtain ⟨t,mt,tu,x,s,entry,ms,ts,eq⟩ := wv y q u e mq mu uz uq
      exact ⟨t,mt,tu,x,s,entry,ms,ts,ih x s entry y t mt eq⟩
    · intro x q u e mq mu uz uq
      obtain ⟨t,mt,tu,y,s,entry,ms,ts,eq⟩ := vw x q u e mq mu uz uq
      exact ⟨t,mt,tu,y,s,entry,ms,ts,ih x q e y t mt eq⟩

theorem forcesEq_trans {a b c p : M} (mp : r p P.carrier) (ab : P.ForcesEq a b p) (bc : P.ForcesEq b c p) : P.ForcesEq a c p := by
  refine name_induction (h:=h) (F:=fun a => ∀ b c p, r p P.carrier → P.ForcesEq a b p → P.ForcesEq b c p → P.ForcesEq a c p) ?_ ?_ a b c p mp ab bc
  · apply allClass (h:=h)
    apply allClass (h:=h)
    apply h.all_mem_class (h.classMap_const _)
    let base := h.classMap_first.comp h h.classMap_first
    let a := base.comp h h.classMap_first
    let b := base.comp h h.classMap_second
    let c := h.classMap_first.comp h h.classMap_second
    exact h.implication_class (P.atomicEquality.definable a b h.classMap_second)
      (h.implication_class (P.atomicEquality.definable b c h.classMap_second) (P.atomicEquality.definable a c h.classMap_second))
  · intro a ih b c p mp ab bc
    obtain ⟨ab,ba⟩ := (P.atomicEquality.unfold_eq _ _ _ mp).1 ab
    obtain ⟨bc,cb⟩ := (P.atomicEquality.unfold_eq _ _ _ mp).1 bc
    apply (P.atomicEquality.unfold_eq _ _ _ mp).2
    constructor
    · intro x q z ent mq mz zp zq
      obtain ⟨t,mt,tz,y,s,yb,ms,ts,xy⟩ := ab x q z ent mq mz zp zq
      obtain ⟨u,mu,ut,w,v,wc,mv,uv,yw⟩ := bc y s t yb ms mt (P.trans _ mt _ mz _ mp tz zp) ts
      exact ⟨u,mu,P.trans _ mu _ mt _ mz ut tz,w,v,wc,mv,uv,ih x q ent y w u mu (P.forcesEq_mono mt mu ut xy) yw⟩
    · intro w q z ent mq mz zp zq
      obtain ⟨t,mt,tz,y,s,yb,ms,ts,yw⟩ := cb w q z ent mq mz zp zq
      obtain ⟨u,mu,ut,x,v,xa,mv,uv,xy⟩ := ba y s t yb ms mt (P.trans _ mt _ mz _ mp tz zp) ts
      exact ⟨u,mu,P.trans _ mu _ mt _ mz ut tz,x,v,xa,mv,uv,ih x v xa y w u mu xy (P.forcesEq_mono mt mu ut yw)⟩

theorem forcesMem_congr {a b x y p : M} (mp : r p P.carrier) (ab : P.ForcesEq a b p) (xy : P.ForcesEq x y p)
    (ax : P.ForcesMem a x p) : P.ForcesMem b y p := by
  intro q mq qp
  obtain ⟨t,mt,tq,z,s,zx,ms,ts,az⟩ := ax q mq qp
  have tp := P.trans _ mt _ mq _ mp tq qp
  obtain ⟨u,mu,ut,v,w,vy,mw,uw,zv⟩ := ((P.atomicEquality.unfold_eq _ _ _ mp).1 xy).1 z s t zx ms mt tp ts
  exact ⟨u,mu,P.trans _ mu _ mt _ mq ut tq,v,w,vy,mw,uw,P.forcesEq_trans mu (P.forcesEq_mono mt mu ut
    (P.forcesEq_trans mt (P.forcesEq_symm mt (P.forcesEq_mono mp mt tp ab)) az)) zv⟩

end
end Cotorsion.GBC.ForcingOrder
