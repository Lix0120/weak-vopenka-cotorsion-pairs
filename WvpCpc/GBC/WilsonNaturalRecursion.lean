import WvpCpc.GBC.ClassSeparation

namespace Cotorsion.GBC.Wilson.NaturalNumbers
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)

/-- Iteration of a class function along the natural numbers of the model. -/
theorem iteration {s : M → M} (cs : h.ClassMap s) (x : M) :
    ∃ B f, IsFunction r N.set B f ∧ h.value f h.emptySet = x ∧ ∀ i, r i N.set → h.value f (h.successor i) = s (h.value f i) := by
  classical
  let Z := {p | h.domain p = h.emptySet}
  have cz : Z ∈ classes := h.classMap_domain.equalizer h (h.classMap_const h.emptySet)
  let step (p : M) := if _ : p ∈ Z then x else s (h.value p (h.unionSet (h.domain p)))
  have cstep : h.ClassMap step := Model.ClassMap.ite h cz (h.classMap_const x)
    ((h.classMap_id.apply h (h.classMap_domain.comp h h.classMap_unionSet)).comp h cs)
  obtain ⟨G,cG,dom,rec⟩ := cstep.recursion h
  have uniq (a y z : M) (ey : Rel r G a y) (ez : Rel r G a z) : y = z := by
    obtain ⟨p,pg,ep⟩ := ey
    obtain ⟨b,t,ob,bt⟩ := dom _ pg
    have e := h.opair_inj ((h.ordered_iff.1 ep).symm.trans (h.ordered_iff.1 bt))
    exact (rec a (e.1 ▸ ob)).1.unique ⟨p,pg,ep⟩ ez
  let g := h.classValue G
  have cg : h.ClassMap g := h.classMap_classValue cG uniq
  have gr (i : M) (oi : OrdinalIn r i) : Rel r G i (g i) := h.classValue_rel (rec i oi).1.exists
  have hist (i : M) (oi : OrdinalIn r i) : ∃ p, h.domain p = i ∧ (∀ j, r j i → h.value p j = g j) ∧ g i = step p := by
    obtain ⟨_,p,domp,sp⟩ := rec i oi
    exact ⟨_,h.initial_domain domp (fun j hj => (rec j (Model.ordinal_mem oi hj)).1.exists),
      fun j hj => h.initial_value domp hj (gr j (Model.ordinal_mem oi hj)) (rec j (Model.ordinal_mem oi hj)).1,(sp _).1 (gr i oi)⟩
  obtain ⟨B,f,ff,ev,_⟩ := cg.onSet h N.set
  refine ⟨B,f,ff,?_,?_⟩
  · obtain ⟨p,dp,_,gp⟩ := hist _ h.empty_ordinal
    rw [ev _ N.zero,gp]
    exact dif_pos (show p ∈ Z from dp)
  · intro i hi
    have oi := Model.ordinal_mem N.ordinal hi
    obtain ⟨p,dp,ep,gp⟩ := hist _ (h.successor_ordinal oi)
    have nz : p ∉ Z := fun e => h.successor_ne_empty i (dp.symm.trans e)
    rw [ev _ (N.succ hi),gp,ev i hi]
    unfold step
    rw [dif_neg nz,dp,h.union_successor oi,ep i ((h.mem_successor _ _).2 (Or.inl rfl))]

/-- Dependent choice for a serial internal class relation on a class of states. -/
theorem dependent_choice {S D : Set M} (cs : S ∈ classes) (cd : D ∈ classes) {x : M} (hx : x ∈ S)
    (next : ∀ a, a ∈ S → ∃ b, b ∈ S ∧ Rel r D a b) :
    ∃ B f, IsFunction r N.set B f ∧ h.value f h.emptySet = x ∧
      ∀ i, r i N.set → h.value f i ∈ S ∧ Rel r D (h.value f i) (h.value f (h.successor i)) := by
  let E := {p | p ∈ D ∧ h.second p ∈ S}
  have ce : E ∈ classes := h.class_conj cd (h.classMap_second.preimage h cs)
  have rel (a b : M) : Rel r E a b ↔ Rel r D a b ∧ b ∈ S := by simp [h.rel_iff,E]
  obtain ⟨g,cg,eg⟩ := h.choiceMap ce
  have step {a : M} (sa : a ∈ S) : Rel r D a (g a) ∧ g a ∈ S := by
    obtain ⟨b,sb,ab⟩ := next a sa
    exact (rel _ _).1 (eg a ⟨b,(rel _ _).2 ⟨ab,sb⟩⟩)
  obtain ⟨B,f,ff,zero,succ⟩ := N.iteration cg x
  let P := {i | h.value f i ∈ S}
  have cP : P ∈ classes := ((h.classMap_const f).apply h h.classMap_id).preimage h cs
  have ok := N.induction_class cP (show h.value f h.emptySet ∈ S from zero ▸ hx) (fun i hi ih =>
    show h.value f (h.successor i) ∈ S from succ i hi ▸ (step ih).2)
  exact ⟨B,f,ff,zero,fun i hi => ⟨ok i hi,succ i hi ▸ (step (ok i hi)).1⟩⟩

end Cotorsion.GBC.Wilson.NaturalNumbers
