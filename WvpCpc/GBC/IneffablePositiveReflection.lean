import WvpCpc.GBC.IneffablePositiveCritical
import WvpCpc.GBC.IneffableClass

namespace Cotorsion.GBC.Ineffable.Decisions
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {A B κ : M} {D : Decisions P A B} (c : D.toSetDecisions.Critical κ)
noncomputable section
include c

theorem above_named {θ : M} (ot : OrdinalIn r θ)
    (named : ∀ i, r i (h.successor θ) → ∀ p, r p P.carrier → D.sets p (h.upair i i) (h.upair i i)) : r θ κ := by
  have not_below : ¬r κ (h.successor θ) := by
    intro m
    have e := D.sets_unique c.condition_mem (SetDecisions.singleton_subset (h:=h) (c.source _ c.member)) c.atom (named κ m _ c.condition_mem)
    exact c.omitted (e.symm ▸ h.mem_upair.2 (Or.inl rfl))
  rcases h.ordinal_trichotomy ot c.ordinal with tk | tk | kt
  · exact tk
  · exact (not_below ((h.mem_successor _ _).2 (Or.inl tk.symm))).elim
  · exact (not_below ((h.mem_successor _ _).2 (Or.inr kt))).elim

theorem reflects_list (N : NaturalNumbers h) {U : M → M} (cu : h.ClassMap U) (below : ∀ i, SubsetOf r (U i) i)
    (oA : OrdinalIn r A) (inf : r N.set κ) {IA IB : M}
    (mIA : ∀ i, r i IA ↔ r i A ∧ i ∈ MaterialIneffable.I N) (mIB : ∀ i, r i IB ↔ r i B ∧ i ∈ MaterialIneffable.I N)
    (namedI : ∀ {p}, r p P.carrier → D.sets p IA IB)
    (namedU : ∀ {p}, r p P.carrier → D.listsAt p (listOf h cu A) (listOf h cu B)) :
    κ ∈ MaterialIneffable.I N ∧ MaterialIneffable.CompletelyIneffable N κ (MaterialIneffable.agreement N cu κ) := by
  let F := list_family c oA
  have kI : κ ∈ MaterialIneffable.I N := F.completelyIneffable N c.ordinal inf F.univ
  have val (X i : M) (mi : r i X) : h.value (listOf h cu X) i=U i := (listOf_value h cu mi).trans
    (h.extensional _ _ (fun x => h.mem_interSet.trans ⟨And.left,fun m => ⟨m,below i x m⟩⟩))
  have eq : h.interSet (h.interSet κ IA) (Ineffable.agreement h A (listOf h cu A) (h.value (listOf h cu B) κ)) =
      MaterialIneffable.agreement N cu κ := by
    apply h.extensional
    intro i
    rw [h.mem_interSet,h.mem_interSet,mIA,mem_agreement h,MaterialIneffable.mem_agreement N cu,val B κ c.member]
    constructor
    · rintro ⟨⟨ik,ia,iI⟩,_,e⟩
      exact ⟨ik,iI,(val A i ia).symm.trans e⟩
    · rintro ⟨ik,iI,e⟩
      have ia := c.below _ ik
      exact ⟨⟨ik,ia,iI⟩,ia,(val A i ia).trans e⟩
  have m := named_agreement c oA (fun i mi => ((mIA i).1 mi).1) (listOf_mem h cu oA.1) ((mIB κ).2 ⟨c.member,kI⟩) namedI namedU
  exact ⟨kI,F.completelyIneffable N c.ordinal inf (eq ▸ m)⟩

theorem reflects_I_list (N : NaturalNumbers h) {U : M → M} (cu : h.ClassMap U)
    (below : ∀ i, i ∈ MaterialIneffable.I N → SubsetOf r (U i) i)
    (oA : OrdinalIn r A) (inf : r N.set κ) {IA IB : M}
    (mIA : ∀ i, r i IA ↔ r i A ∧ i ∈ MaterialIneffable.I N) (mIB : ∀ i, r i IB ↔ r i B ∧ i ∈ MaterialIneffable.I N)
    (namedI : ∀ {p}, r p P.carrier → D.sets p IA IB)
    (namedU : ∀ {p}, r p P.carrier → D.listsAt p (listOf h (MaterialIneffable.extendList_class N cu) A)
      (listOf h (MaterialIneffable.extendList_class N cu) B)) :
    κ ∈ MaterialIneffable.I N ∧ MaterialIneffable.CompletelyIneffable N κ (MaterialIneffable.agreement N cu κ) := by
  obtain ⟨m,v⟩ := reflects_list c N (MaterialIneffable.extendList_class N cu) (MaterialIneffable.extendList_below N below)
    oA inf mIA mIB namedI namedU
  exact ⟨m,MaterialIneffable.agreement_extendList N cu m ▸ v⟩

end
end Cotorsion.GBC.Ineffable.Decisions
