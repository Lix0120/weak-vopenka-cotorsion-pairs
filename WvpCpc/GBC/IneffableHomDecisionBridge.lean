import WvpCpc.GBC.IneffableHomOperations
import WvpCpc.GBC.IneffableRestriction
import WvpCpc.GBC.IneffablePositiveReflection

namespace Cotorsion.GBC.Ineffable.Data
open Wilson RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {θ A B t : M} {P : ForcingOrder h} {d : Data h}
variable (u : (language h N θ).HomName P (d.stage θ A) (d.stage θ B) t)
noncomputable section

def toDecisions (oa : OrdinalIn r A) : Decisions P A B where
  sets := SetValue P t
  sets_class cp cX cx := forcesValue_class P t cp (cX.comp h (setTag_class h)) (cx.comp h (setTag_class h))
  set_mem mp sub f := (setTag_mem h).1 ((d.stage_carrier θ B) ▸ u.forced_value_mem mp
    ((d.stage_carrier θ A).symm ▸ (setTag_mem h).2 sub) f)
  sets_mono mp mq qp f := HomName.forces_mono mp mq qp f
  sets_dense := sets_dense u
  sets_unique mp sub f g := (h.opair_inj (u.forced_unique mp
    ((d.stage_carrier θ A).symm ▸ (setTag_mem h).2 sub) f g)).2
  empty _ := force_empty u
  cap := force_cap u
  compl := force_compl u
  listsAt := ListValue P t
  list_mem mp ml f := (listTag_mem h).1 ((d.stage_carrier θ B) ▸ u.forced_value_mem mp
    ((d.stage_carrier θ A).symm ▸ (listTag_mem h).2 ml) f)
  lists_mono mp mq qp f := HomName.forces_mono mp mq qp f
  lists_dense := lists_dense u
  emptyList _ := force_emptyList u oa
  agreement := force_agreement u

include u in
theorem force_atom {p ξ : M} (mξ : r ξ (h.successor θ)) :
    ForcesValue P t p (namedAtom (h:=h) A ξ) (namedAtom (h:=h) B ξ) := by
  intro q mq _ z dec
  let x : Fin 1 → M := fun _ => namedAtom (h:=h) A ξ
  let y : Fin 1 → M := fun _ => z
  have mx : ∀ j, r (x j) (vertices h A) := fun _ => (setTag_mem h).2 (fun _ m => (h.mem_interSet.1 m).2)
  have src : r (h.finFunction x) (relation (h:=h) (d.stage θ A) (atom h ξ)) := by
    rw [d.stage_atom A mξ,mem_atomRow (h:=h)]
    exact ⟨h.finFunction_function mx,h.finFunction_value mx 0⟩
  have ar : h.value (language h N θ).arity (atom h ξ)=h.natOrdinal 1 :=
    (arityTable_value h (atom_mem mξ)).trans (arityAt_atom h ξ)
  have out := u.preserve_finite (x:=x) (y:=y) mq (atom_mem mξ) ar src (fun _ => dec)
  rw [d.stage_atom B mξ,mem_atomRow (h:=h)] at out
  have my : ∀ j, r (y j) (vertices h B) := fun _ => (d.stage_carrier θ B) ▸ (u.parts dec).2
  exact (h.finFunction_value my 0).symm.trans out.2

theorem namedAtom_of_mem {ξ A : M} (m : r ξ A) : namedAtom (h:=h) A ξ=setTag h (h.upair ξ ξ) := by
  apply congrArg (setTag h)
  exact h.extensional _ _ (fun x => h.mem_interSet.trans
    ⟨And.left,fun a => ⟨a,SetDecisions.singleton_subset (h:=h) m x a⟩⟩)

include u in
theorem above_of_critical (oa : OrdinalIn r A) {κ : M} (c : (toDecisions u oa).toSetDecisions.Critical κ)
    (ot : OrdinalIn r θ) : r θ κ := by
  have ne : ¬r κ (h.successor θ) := by
    intro mk
    have atom := force_atom u (p:=c.condition) mk
    rw [namedAtom_of_mem (c.source _ c.member),namedAtom_of_mem c.member] at atom
    have e := (toDecisions u oa).sets_unique c.condition_mem (SetDecisions.singleton_subset (h:=h) (c.source _ c.member)) c.atom atom
    exact c.omitted (e.symm ▸ h.mem_upair.2 (Or.inl rfl))
  rcases h.ordinal_trichotomy ot c.ordinal with tk | eq | kt
  · exact tk
  · exact (ne ((h.mem_successor _ _).2 (Or.inl eq.symm))).elim
  · exact (ne ((h.mem_successor _ _).2 (Or.inr kt))).elim

include u in
theorem critical_of_decision (oa : OrdinalIn r A) (ob : OrdinalIn r B) (ba : SubsetOf r B A)
    {p x y : M} (dec : Decides (h:=h) t p x y) (wrong : y≠down (h:=h) B x) :
    ∃ κ, Nonempty ((toDecisions u oa).toSetDecisions.Critical κ) := by
  obtain ⟨⟨mp,mx⟩,_⟩ := u.parts dec
  have force := u.forces_of_decides mp dec
  apply (toDecisions u oa).critical_of_noncanonical ba ob
  rcases (mem_vertices h).1 ((d.stage_carrier θ A) ▸ mx) with ⟨s,ms,eq⟩ | ⟨l,ml,eq⟩
  · subst x
    obtain ⟨s',_,eq⟩ := set_sort u mp ms force
    subst y
    exact Or.inl ⟨p,s,s',mp,ms,force,fun e => wrong ((congrArg (setTag h) e).trans (down_set B s).symm)⟩
  · subst x
    obtain ⟨a,_,eq⟩ := list_sort u mp ml force
    subst y
    exact Or.inr ⟨p,l,a,mp,ml,force,fun e => wrong ((congrArg (listTag h) e).trans (down_list B l).symm)⟩

end
end Cotorsion.GBC.Ineffable.Data
