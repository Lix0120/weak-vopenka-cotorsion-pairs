import WvpCpc.GBC.IneffablePositiveDecisions
import WvpCpc.GBC.IneffableFamily

namespace Cotorsion.GBC.Ineffable.Decisions
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {A B κ : M} {D : Decisions P A B} (c : D.toSetDecisions.Critical κ)
noncomputable section

private theorem inter_eq_of_subset {X Y : M} (xy : SubsetOf r X Y) : h.interSet X Y=X :=
  h.extensional _ _ (fun y => h.mem_interSet.trans ⟨And.left,fun m => ⟨m,xy y m⟩⟩)

theorem agreement_positive {S l : M} (ms : r S c.family) (ml : r l (lists h A)) :
    ∃ Z, SubsetOf r Z κ ∧ r (h.interSet S (Ineffable.agreement h A l Z)) c.family := by
  obtain ⟨sk,p,mp,pc,s,vs,ks⟩ := c.mem_family.1 ms
  obtain ⟨q,mq,qp,a,va⟩ := D.lists_dense mp ml
  let Z := h.value a κ
  have zk : SubsetOf r Z κ := ((mem_lists h).1 (D.list_mem mq ml va)).2 κ c.member
  have zA : SubsetOf r Z A := fun _ m => c.below _ (zk _ m)
  obtain ⟨u,mu,uq,z,vz⟩ := D.sets_dense mq zA
  have eq := c.restrict_at mu zA vz
  have agree := D.agreement mu ml zA (D.lists_mono mq mu uq va) vz
  have m : r κ (Ineffable.agreement h B a z) := (mem_agreement h).2 ⟨c.member,(inter_eq_of_subset zk).symm.trans eq.symm⟩
  have cap := D.cap mu (show SubsetOf r S A from fun _ hx => c.below _ (sk _ hx))
    (show SubsetOf r (Ineffable.agreement h A l Z) A from fun _ hx => ((mem_agreement h).1 hx).1)
    (D.sets_mono mp mu (P.trans _ mu _ mq _ mp uq qp) vs) agree
  exact ⟨Z,zk,c.mem_family.2 ⟨fun _ hx => sk _ (h.mem_interSet.1 hx).1,u,mu,
    P.trans _ mu _ mp _ c.condition_mem (P.trans _ mu _ mq _ mp uq qp) pc,_,cap,h.mem_interSet.2 ⟨ks,m⟩⟩⟩

theorem list_property (oA : OrdinalIn r A) : MaterialIneffable.ListProperty h κ c.family := by
  intro S ms l ml
  let cu := (h.classMap_const l).apply h h.classMap_id
  let a := listOf h cu A
  obtain ⟨Z,zk,mH⟩ := agreement_positive c ms (listOf_mem h cu oA.1)
  refine ⟨Z,zk,h.interSet S (Ineffable.agreement h A a Z),mH,?_⟩
  intro ξ mξ
  obtain ⟨ξS,ξa⟩ := h.mem_interSet.1 mξ
  obtain ⟨ξA,ev⟩ := (mem_agreement h).1 ξa
  have value : h.value a ξ=h.value l ξ := (listOf_value h cu ξA).trans (inter_eq_of_subset (ml.2 ξ ξS))
  exact ⟨ξS,value.symm.trans ev⟩

theorem list_family (oA : OrdinalIn r A) : MaterialIneffable.ListFamily h κ c.family where
  univ := positive_univ c oA
  empty := c.empty_not_mem
  below _ m := (c.mem_family.1 m).1
  upward _ _ m sub below := c.upward m sub below
  tail _ ms _ mη := positive_tail c oA ms mη
  lists := list_property c oA

/-- The named ordinal class and the named list give the agreement set in the ground family. -/
theorem named_agreement {T t l a : M} (oA : OrdinalIn r A)
    (TA : SubsetOf r T A) (ml : r l (lists h A)) (mt : r κ t)
    (namedSet : ∀ {p}, r p P.carrier → D.sets p T t)
    (namedList : ∀ {p}, r p P.carrier → D.listsAt p l a) :
    r (h.interSet (h.interSet κ T) (Ineffable.agreement h A l (h.value a κ))) c.family := by
  obtain ⟨_,q,mq,qc,s,vs,ms⟩ := c.mem_family.1 (positive_univ c oA)
  let Z := h.value a κ
  have zk : SubsetOf r Z κ := ((mem_lists h).1 (D.list_mem mq ml (namedList mq))).2 κ c.member
  have zA : SubsetOf r Z A := fun _ m => c.below _ (zk _ m)
  obtain ⟨u,mu,uq,z,vz⟩ := D.sets_dense mq zA
  have vkt := D.cap mu c.below TA (D.sets_mono mq mu uq vs) (namedSet mu)
  have vt := D.agreement mu ml zA (namedList mu) vz
  have cap := D.cap mu (show SubsetOf r (h.interSet κ T) A from fun _ m => c.below _ (h.mem_interSet.1 m).1)
    (show SubsetOf r (Ineffable.agreement h A l Z) A from fun _ m => ((mem_agreement h).1 m).1) vkt vt
  have agree : r κ (Ineffable.agreement h B a z) := (mem_agreement h).2 ⟨c.member,(inter_eq_of_subset zk).symm.trans (c.restrict_at mu zA vz).symm⟩
  exact c.mem_family.2 ⟨fun _ m => (h.mem_interSet.1 (h.mem_interSet.1 m).1).1,u,mu,
    P.trans _ mu _ mq _ c.condition_mem uq qc,_,cap,h.mem_interSet.2 ⟨h.mem_interSet.2 ⟨ms,mt⟩,agree⟩⟩

end
end Cotorsion.GBC.Ineffable.Decisions
