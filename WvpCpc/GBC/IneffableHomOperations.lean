import WvpCpc.GBC.IneffableHomDecisions

namespace Cotorsion.GBC.Ineffable.Data
open Wilson RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {θ A B t : M} {P : ForcingOrder h} {d : Data h}
variable (u : (language h N θ).HomName P (d.stage θ A) (d.stage θ B) t)
noncomputable section

include u in
theorem force_constant (i : Fin 9) (ar : arities i=1) {p x y : M} (mx : r x (vertices h A))
    (src : ∀ v : Fin 3 → M, v 0=x → d.satisfies A v i) (dst : ∀ v : Fin 3 → M, d.satisfies B v i → v 0=y) :
    ForcesValue P t p x y := by
  intro q mq _ z dec
  obtain ⟨v,sv,ev⟩ := forced_unary u i ar mq mx (u.forces_of_decides mq dec) src
  exact ev.symm.trans (dst v sv)

include u in
theorem force_unary_operation (i : Fin 9) (ar : arities i=2) {p a x b y : M} (mp : r p P.carrier)
    (ma : r a (vertices h A)) (mx : r x (vertices h A)) (fa : ForcesValue P t p a b)
    (src : ∀ v : Fin 3 → M, v 0=a → v 1=x → d.satisfies A v i)
    (dst : ∀ v : Fin 3 → M, d.satisfies B v i → v 0=b → v 1=y) : ForcesValue P t p x y := by
  intro q mq qp z dec
  let vs : Fin 2 → M := ![a,x]
  let ws : Fin 2 → M := ![b,z]
  have m : ∀ j, r (vs j) (vertices h A) := by intro j; fin_cases j; exact ma; exact mx
  have fs : ∀ j, ForcesValue P t q (vs j) (ws j) := by
    intro j
    fin_cases j
    · exact HomName.forces_mono mp mq qp fa
    · exact u.forces_of_decides mq dec
  obtain ⟨v,sv,ev⟩ := forced_row u i ar mq vs ws m fs (fun v e => src v (e 0 0 rfl) (e 1 1 rfl))
  exact (ev 1 1 rfl).symm.trans (dst v sv (ev 0 0 rfl))

include u in
theorem force_binary_operation (i : Fin 9) (ar : arities i=3) {p a b x c e y : M} (mp : r p P.carrier)
    (ma : r a (vertices h A)) (mb : r b (vertices h A)) (mx : r x (vertices h A)) (fa : ForcesValue P t p a c) (fb : ForcesValue P t p b e)
    (src : ∀ v : Fin 3 → M, v 0=a → v 1=b → v 2=x → d.satisfies A v i)
    (dst : ∀ v : Fin 3 → M, d.satisfies B v i → v 0=c → v 1=e → v 2=y) : ForcesValue P t p x y := by
  intro q mq qp z dec
  let vs : Fin 3 → M := ![a,b,x]
  let ws : Fin 3 → M := ![c,e,z]
  have m : ∀ j, r (vs j) (vertices h A) := by intro j; fin_cases j; exact ma; exact mb; exact mx
  have fs : ∀ j, ForcesValue P t q (vs j) (ws j) := by
    intro j
    fin_cases j
    · exact HomName.forces_mono mp mq qp fa
    · exact HomName.forces_mono mp mq qp fb
    · exact u.forces_of_decides mq dec
  obtain ⟨v,sv,ev⟩ := forced_row u i ar mq vs ws m fs (fun v q => src v (q 0 0 rfl) (q 1 1 rfl) (q 2 2 rfl))
  exact (ev 2 2 rfl).symm.trans (dst v sv (ev 0 0 rfl) (ev 1 1 rfl))

include u in
theorem force_empty {p : M} : SetValue P t p h.emptySet h.emptySet :=
  force_constant u 2 rfl ((setTag_mem h).2 (fun _ m => (h.not_mem_empty _ m).elim)) (fun _ e => e) (fun _ e => e)

include u in
theorem force_marked {p : M} : SetValue P t p (d.markedSet A) (d.markedSet B) :=
  force_constant u 3 rfl ((setTag_mem h).2 (fun _ m => (d.mem_markedSet.1 m).1)) (fun _ e => e) (fun _ e => e)

include u in
theorem force_listOf (oa : OrdinalIn r A) {p : M} : ListValue P t p (listOf h d.entry_class A) (listOf h d.entry_class B) :=
  force_constant u 4 rfl ((listTag_mem h).2 (listOf_mem h _ oa.1)) (fun _ e => e) (fun _ e => e)

include u in
theorem force_emptyList (oa : OrdinalIn r A) {p : M} : ListValue P t p (emptyList h A) (emptyList h B) :=
  force_constant u 5 rfl ((listTag_mem h).2 (listOf_mem h _ oa.1)) (fun _ e => e) (fun _ e => e)

include u in
theorem force_compl {p X x : M} (mp : r p P.carrier) (sub : SubsetOf r X A) (fs : SetValue P t p X x) :
    SetValue P t p (h.diffSet A X) (h.diffSet B x) := by
  apply force_unary_operation u 6 rfl mp ((setTag_mem h).2 sub) ((setTag_mem h).2 (fun _ m => (h.mem_diffSet.1 m).1)) fs
  · intro v a b
    change h.first (v 0)=_ ∧ v 1=setTag h (h.diffSet A (h.second (v 0)))
    simp only [a,b,setTag,h.first_pair,h.second_pair,and_self]
  · intro v sv a
    change h.first (v 0)=_ ∧ v 1=setTag h (h.diffSet B (h.second (v 0))) at sv
    simpa only [a,setTag,h.second_pair] using sv.2

include u in
theorem force_cap {p X Y x y : M} (mp : r p P.carrier) (sx : SubsetOf r X A) (sy : SubsetOf r Y A) (fx : SetValue P t p X x) (fy : SetValue P t p Y y) :
    SetValue P t p (h.interSet X Y) (h.interSet x y) := by
  apply force_binary_operation u 7 rfl mp ((setTag_mem h).2 sx) ((setTag_mem h).2 sy)
    ((setTag_mem h).2 (fun _ m => sx _ (h.mem_interSet.1 m).1)) fx fy
  · intro v a b c
    change h.first (v 0)=_ ∧ h.first (v 1)=_ ∧ v 2=setTag h (h.interSet (h.second (v 0)) (h.second (v 1)))
    simp only [a,b,c,setTag,h.first_pair,h.second_pair,and_self]
  · intro v sv a b
    change h.first (v 0)=_ ∧ h.first (v 1)=_ ∧ v 2=setTag h (h.interSet (h.second (v 0)) (h.second (v 1))) at sv
    simpa only [a,b,setTag,h.second_pair] using sv.2.2

include u in
theorem force_agreement {p l X a x : M} (mp : r p P.carrier) (ml : r l (lists h A)) (sx : SubsetOf r X A)
    (fl : ListValue P t p l a) (fx : SetValue P t p X x) : SetValue P t p (agreement h A l X) (agreement h B a x) := by
  apply force_binary_operation u 8 rfl mp ((listTag_mem h).2 ml) ((setTag_mem h).2 sx)
    ((setTag_mem h).2 (fun _ m => ((mem_agreement h).1 m).1)) fl fx
  · intro v a b c
    change h.first (v 0)=_ ∧ h.first (v 1)=_ ∧ v 2=setTag h (agreement h A (h.second (v 0)) (h.second (v 1)))
    simp only [a,b,c,setTag,listTag,h.first_pair,h.second_pair,and_self]
  · intro v s e e'
    change h.first (v 0)=_ ∧ h.first (v 1)=_ ∧ v 2=setTag h (agreement h B (h.second (v 0)) (h.second (v 1))) at s
    simpa only [e,e',setTag,listTag,h.second_pair] using s.2.2

end
end Cotorsion.GBC.Ineffable.Data
