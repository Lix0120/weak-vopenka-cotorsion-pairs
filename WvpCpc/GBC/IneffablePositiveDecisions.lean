import WvpCpc.GBC.IneffablePositiveSets
import WvpCpc.GBC.IneffableLists

namespace Cotorsion.GBC.Ineffable
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

structure Decisions (P : ForcingOrder h) (A B : M) extends SetDecisions P A B where
  listsAt : M → M → M → Prop
  list_mem : ∀ {p l a}, r p P.carrier → r l (lists h A) → listsAt p l a → r a (lists h B)
  lists_mono : ∀ {p q l a}, r p P.carrier → r q P.carrier → P.Le q p → listsAt p l a → listsAt q l a
  lists_dense : ∀ {p l}, r p P.carrier → r l (lists h A) → ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ a, listsAt q l a
  emptyList : ∀ {p}, r p P.carrier → listsAt p (Ineffable.emptyList h A) (Ineffable.emptyList h B)
  agreement : ∀ {p l X a x}, r p P.carrier → r l (lists h A) → SubsetOf r X A → listsAt p l a → sets p X x →
    sets p (Ineffable.agreement h A l X) (Ineffable.agreement h B a x)

namespace Decisions
variable {P : ForcingOrder h} {A B : M} (D : Decisions P A B)

theorem singleton_inter_empty {η i : M} : h.emptySet=h.interSet (h.upair η η) i ↔ ¬ r η i := by
  constructor
  · intro eq m
    apply h.not_mem_empty η
    rw [eq]
    exact h.mem_interSet.2 ⟨h.mem_upair.2 (Or.inl rfl),m⟩
  · intro ne
    apply h.extensional
    intro x
    refine ⟨fun m => (h.not_mem_empty x m).elim,fun q => ?_⟩
    obtain ⟨mx,inI⟩ := h.mem_interSet.1 q
    exact (ne ((or_self_iff.1 (h.mem_upair.1 mx) : x=η) ▸ inI)).elim

theorem initial_agreement (oA : OrdinalIn r A) {η : M} (mη : r η A) :
    Ineffable.agreement h A (Ineffable.emptyList h A) (h.upair η η)=h.successor η := by
  apply h.extensional
  intro x
  rw [mem_agreement h,h.mem_successor]
  refine ⟨fun m => ?_,fun m => ?_⟩
  · obtain ⟨mx,e⟩ := m
    rw [emptyList_value h mx] at e
    exact (h.ordinal_trichotomy (Model.ordinal_mem oA mx) (Model.ordinal_mem oA mη)).elim Or.inr
      (fun s => s.elim Or.inl (fun a => ((singleton_inter_empty (h:=h)).1 e a).elim))
  · have mx := m.elim (fun e => e.symm ▸ mη) (fun a => oA.1 η mη _ a)
    refine ⟨mx,(emptyList_value h mx).trans ((singleton_inter_empty (h:=h)).2 ?_)⟩
    rcases m with rfl | xe
    · exact h.mem_irrefl _
    · exact fun ex => h.mem_irrefl x ((Model.ordinal_mem oA mx).1 η ex x xe)

variable {D}
theorem initial_value {κ η q s : M} (c : D.toSetDecisions.Critical κ) (oA : OrdinalIn r A) (mη : r η A)
    (mq : r q P.carrier) (vs : D.sets q (h.successor η) s) : r κ s ↔ ¬r η κ := by
  have sub := SetDecisions.singleton_subset (h:=h) mη
  obtain ⟨u,mu,uq,v,vv⟩ := D.sets_dense mq sub
  have emp : r (Ineffable.emptyList h A) (lists h A) := listOf_mem h _ oA.1
  have va := D.agreement mu emp sub (D.emptyList mu) vv
  rw [initial_agreement oA mη] at va
  have ss : SubsetOf r (h.successor η) A := fun x mx => ((h.mem_successor _ _).1 mx).elim (fun e => e.symm ▸ mη) (oA.1 η mη x)
  have eq := D.sets_unique mu ss (D.sets_mono mq mu uq vs) va
  rw [eq,mem_agreement h,emptyList_value h c.member,c.restrict_at mu sub vv]
  exact ⟨fun m => (singleton_inter_empty (h:=h)).1 m.2,fun m => ⟨c.member,(singleton_inter_empty (h:=h)).2 m⟩⟩

theorem positive_univ {κ : M} (c : D.toSetDecisions.Critical κ) (oA : OrdinalIn r A) : r κ c.family := by
  have mκ := c.source κ c.member
  have ss : SubsetOf r (h.successor κ) A := fun x mx => ((h.mem_successor _ _).1 mx).elim (fun e => e.symm ▸ mκ) (oA.1 κ mκ x)
  obtain ⟨q,mq,qp,s,vs⟩ := D.sets_dense c.condition_mem ss
  have single := SetDecisions.singleton_subset (h:=h) mκ
  have comp := D.compl mq single (D.sets_mono c.condition_mem mq qp c.atom)
  have dc : SubsetOf r (h.diffSet A (h.upair κ κ)) A := fun _ m => (h.mem_diffSet.1 m).1
  have cap := D.cap mq ss dc vs comp
  have eq : h.interSet (h.successor κ) (h.diffSet A (h.upair κ κ))=κ := by
    apply h.extensional
    intro x
    simp only [h.mem_interSet,h.mem_successor,h.mem_diffSet,h.mem_upair,or_self]
    exact ⟨fun z => z.1.elim (fun e => (z.2.2 e).elim) id,fun m => ⟨Or.inr m,c.below _ m,fun e => h.mem_irrefl κ (e ▸ m)⟩⟩
  rw [eq] at cap
  exact c.mem_family.2 ⟨fun _ m => m,q,mq,qp,_,cap,h.mem_interSet.2 ⟨(initial_value c oA mκ mq vs).2 (h.mem_irrefl κ),
    h.mem_diffSet.2 ⟨c.member,c.omitted⟩⟩⟩

theorem positive_tail {κ S η : M} (c : D.toSetDecisions.Critical κ) (oA : OrdinalIn r A) (mS : r S c.family) (mη : r η κ) :
    r (h.diffSet S (h.successor η)) c.family := by
  have ma := c.below _ mη
  have ss : SubsetOf r (h.successor η) A := fun x mx => ((h.mem_successor _ _).1 mx).elim (fun e => e.symm ▸ ma) (oA.1 η ma x)
  obtain ⟨sk,q,mq,qp,s,vs,ms⟩ := c.mem_family.1 mS
  obtain ⟨u,mu,uq,t,vt⟩ := D.sets_dense mq ss
  have ds := D.compl mu ss vt
  have sA : SubsetOf r S A := fun _ m => c.below _ (sk _ m)
  have cap := D.cap mu sA (show SubsetOf r (h.diffSet A (h.successor η)) A from fun _ m => (h.mem_diffSet.1 m).1)
    (D.sets_mono mq mu uq vs) ds
  have eq : h.interSet S (h.diffSet A (h.successor η))=h.diffSet S (h.successor η) := by
    apply h.extensional
    intro x
    simp only [h.mem_interSet,h.mem_diffSet]
    exact ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,sA _ m.1,m.2⟩⟩
  rw [eq] at cap
  refine c.mem_family.2 ⟨fun _ m => sk _ (h.mem_diffSet.1 m).1,u,mu,P.trans _ mu _ mq _ c.condition_mem uq qp,_,cap,?_⟩
  exact h.mem_interSet.2 ⟨ms,h.mem_diffSet.2 ⟨c.member,fun m => (initial_value c oA ma mu vt).1 m mη⟩⟩

end Decisions
end
end Cotorsion.GBC.Ineffable
