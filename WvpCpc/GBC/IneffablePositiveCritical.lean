import WvpCpc.GBC.IneffablePositiveFamily

namespace Cotorsion.GBC.Ineffable.Decisions
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {A B : M} (D : Decisions P A B)
noncomputable section

theorem set_eq_of_no_bad (ba : SubsetOf r B A) (good : ∀ ξ, r ξ B → ¬ D.Bad ξ) {p X x : M}
    (mp : r p P.carrier) (mX : SubsetOf r X A) (v : D.sets p X x) : x=h.interSet X B := by
  apply h.extensional
  intro ξ
  rw [h.mem_interSet]
  constructor
  · intro m
    have b := D.set_mem mp mX v ξ m
    exact ⟨(D.mem_iff_of_good mp mX v (ba _ b) (good _ b)).1 m,b⟩
  · rintro ⟨u,b⟩
    exact (D.mem_iff_of_good mp mX v (ba _ b) (good _ b)).2 u

theorem list_eq_of_no_bad (ba : SubsetOf r B A) (oB : OrdinalIn r B) (good : ∀ ξ, r ξ B → ¬ D.Bad ξ) {p l a : M}
    (mp : r p P.carrier) (ml : r l (lists h A)) (v : D.listsAt p l a) : a=h.restrict l B := by
  have ma := D.list_mem mp ml v
  apply h.function_ext ((mem_lists h).1 ma).1 ((mem_lists h).1 (restrict_list h ba oB.1 ml)).1
  intro ξ mξ
  let Z := h.value l ξ
  have zξ : SubsetOf r Z ξ := ((mem_lists h).1 ml).2 _ (ba _ mξ)
  have zB : SubsetOf r Z B := fun _ mz => oB.1 _ mξ _ (zξ _ mz)
  have zA : SubsetOf r Z A := fun _ mz => ba _ (zB _ mz)
  obtain ⟨q,mq,qp,z,vz⟩ := D.sets_dense mp zA
  have e : ∀ {U V : M}, SubsetOf r U V → h.interSet U V=U := fun sub =>
    h.extensional _ _ (fun x => h.mem_interSet.trans ⟨And.left,fun m => ⟨m,sub x m⟩⟩)
  have sa := D.agreement mq ml zA (D.lists_mono mp mq qp v) vz
  have eq := D.mem_iff_of_good mq (fun _ m => ((mem_agreement h).1 m).1) sa (ba _ mξ) (good _ mξ)
  have val := ((mem_agreement h).1 (eq.2 ((mem_agreement h).2 ⟨ba _ mξ,(e zξ).symm⟩))).2
  have zz : z=Z := (D.set_eq_of_no_bad ba good mq zA vz).trans (e zB)
  exact val.trans ((congrArg (fun u => h.interSet u ξ) zz).trans ((e zξ).trans (h.restrict_value l mξ).symm))

theorem critical_of_bad (ba : SubsetOf r B A) (oB : OrdinalIn r B) (bad : ∃ ξ, r ξ B ∧ D.Bad ξ) :
    ∃ κ, Nonempty (D.toSetDecisions.Critical κ) := by
  obtain ⟨d,mem⟩ := h.separation _ D.bad_class B
  obtain ⟨ξ,mξ,b⟩ := bad
  obtain ⟨κ,mκ,min⟩ := h.foundation d ⟨ξ,(mem ξ).2 ⟨mξ,b⟩⟩
  obtain ⟨kB,p,mp,v,vp,miss⟩ := (mem κ).1 mκ
  exact ⟨κ,⟨⟨p,mp,Model.ordinal_mem oB kB,ba,oB,kB,fun η mη bη => min η mη ((mem η).2 ⟨oB.1 _ kB _ mη,bη⟩),v,vp,miss⟩⟩⟩

theorem critical_of_noncanonical (ba : SubsetOf r B A) (oB : OrdinalIn r B)
    (bad : (∃ p X x, r p P.carrier ∧ SubsetOf r X A ∧ D.sets p X x ∧ x≠h.interSet X B) ∨
      ∃ p l a, r p P.carrier ∧ r l (lists h A) ∧ D.listsAt p l a ∧ a≠h.restrict l B) :
    ∃ κ, Nonempty (D.toSetDecisions.Critical κ) := by
  apply D.critical_of_bad ba oB
  by_contra! good
  rcases bad with ⟨p,X,x,mp,mX,v,ne⟩ | ⟨p,l,a,mp,ml,v,ne⟩
  · exact ne (D.set_eq_of_no_bad ba good mp mX v)
  · exact ne (D.list_eq_of_no_bad ba oB good mp ml v)

end
end Cotorsion.GBC.Ineffable.Decisions
