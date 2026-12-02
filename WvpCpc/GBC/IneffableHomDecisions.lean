import WvpCpc.GBC.IneffableStructures
import WvpCpc.GBC.IneffablePositiveDecisions
import WvpCpc.GBC.HomNameForces

namespace Cotorsion.GBC.Ineffable.Data
open Wilson RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {θ A B t : M} {P : ForcingOrder h} {d : Data h}
variable (u : (language h N θ).HomName P (d.stage θ A) (d.stage θ B) t)
noncomputable section

def SetValue (P : ForcingOrder h) (t p X x : M) := ForcesValue P t p (setTag h X) (setTag h x)
def ListValue (P : ForcingOrder h) (t p l a : M) := ForcesValue P t p (listTag h l) (listTag h a)

include u in
theorem forced_row {n : ℕ} (i : Fin 9) (arity : arities i=n) {p : M} (mp : r p P.carrier) (x y : Fin n → M)
    (mx : ∀ j, r (x j) (vertices h A)) (forced : ∀ j, ForcesValue P t p (x j) (y j))
    (sat : ∀ v : Fin 3 → M, (∀ j : Fin n, ∀ k : Fin 3, j.val=k.val → v k=x j) → d.satisfies A v i) :
    ∃ v : Fin 3 → M, d.satisfies B v i ∧ ∀ j : Fin n, ∀ k : Fin 3, j.val=k.val → v k=y j := by
  have mx' : ∀ j, r (x j) (h.first (d.stage θ A)) := by simpa only [stage_carrier] using mx
  have ar : h.value (language h N θ).arity (symbol h i)=h.natOrdinal n :=
    (arityTable_value h (symbol_mem θ i)).trans ((arityAt_symbol h N i).trans (congrArg h.natOrdinal arity))
  have src : r (h.finFunction x) (relation (h:=h) (d.stage θ A) (symbol h i)) := by
    rw [d.stage_symbol N,d.mem_row,arity]
    refine ⟨h.finFunction_function mx,sat _ ?_⟩
    intro j k eq
    exact (congrArg (fun a => h.value (h.finFunction x) (h.natOrdinal a)) eq.symm).trans (h.finFunction_value mx j)
  have out := u.preserve_forced mp (symbol_mem θ i) ar mx' src forced
  rw [d.stage_symbol N,d.mem_row] at out
  have my : ∀ j, r (y j) (vertices h B) := fun j => d.stage_carrier θ B ▸ u.forced_value_mem mp (mx' j) (forced j)
  refine ⟨_,out.2,fun j k eq => ?_⟩
  exact (congrArg (fun a => h.value (h.finFunction y) (h.natOrdinal a)) eq.symm).trans (h.finFunction_value my j)

include u in
theorem forced_unary (i : Fin 9) (ar : arities i=1) {p x y : M} (mp : r p P.carrier) (mx : r x (vertices h A))
    (forced : ForcesValue P t p x y) (sat : ∀ v : Fin 3 → M, v 0=x → d.satisfies A v i) :
    ∃ v : Fin 3 → M, d.satisfies B v i ∧ v 0=y := by
  obtain ⟨v,ff,ev⟩ := forced_row u i ar mp (fun _ => x) (fun _ => y) (fun _ => mx) (fun _ => forced)
    (fun v ev => sat v (ev 0 0 rfl))
  exact ⟨v,ff,ev 0 0 rfl⟩

include u in
theorem set_sort {p X z : M} (mp : r p P.carrier) (sub : SubsetOf r X A) (forced : ForcesValue P t p (setTag h X) z) :
    ∃ x, SubsetOf r x B ∧ setTag h x=z := by
  obtain ⟨v,mv,ev⟩ := forced_unary u 0 rfl mp ((setTag_mem h).2 sub) forced (fun v e => by
    change h.first (v 0)=h.natOrdinal 0
    rw [e]; exact h.first_pair ..)
  have tag : h.first z=h.natOrdinal 0 := ev ▸ mv
  have mz : r z (vertices h B) := d.stage_carrier θ B ▸ u.forced_value_mem mp
    ((d.stage_carrier θ A).symm ▸ (setTag_mem h).2 sub) forced
  rcases (mem_vertices h).1 mz with s | ⟨l,_,e⟩
  · exact s
  · exact (tag_ne h (tag.symm.trans ((congrArg h.first e.symm).trans (h.first_pair ..)))).elim

include u in
theorem list_sort {p l z : M} (mp : r p P.carrier) (ml : r l (lists h A)) (forced : ForcesValue P t p (listTag h l) z) :
    ∃ a, r a (lists h B) ∧ listTag h a=z := by
  obtain ⟨v,mv,ev⟩ := forced_unary u 1 rfl mp ((listTag_mem h).2 ml) forced (fun v e => by
    change h.first (v 0)=h.natOrdinal 1
    rw [e]; exact h.first_pair ..)
  have tag : h.first z=h.natOrdinal 1 := ev ▸ mv
  have mz : r z (vertices h B) := d.stage_carrier θ B ▸ u.forced_value_mem mp
    ((d.stage_carrier θ A).symm ▸ (listTag_mem h).2 ml) forced
  rcases (mem_vertices h).1 mz with ⟨X,_,e⟩ | s
  · exact (tag_ne h (((h.first_pair ..).symm.trans (congrArg h.first e)).trans tag)).elim
  · exact s

include u in
theorem sets_dense {p X : M} (mp : r p P.carrier) (sX : SubsetOf r X A) :
    ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ x, SetValue P t q X x := by
  obtain ⟨q,mq,qp,y,dec⟩ := u.dense p mp _ ((d.stage_carrier θ A).symm ▸ (setTag_mem h).2 sX)
  have f := u.forces_of_decides mq dec
  obtain ⟨x,_,e⟩ := set_sort u mq sX f
  subst y
  exact ⟨q,mq,qp,x,f⟩

include u in
theorem lists_dense {p l : M} (mp : r p P.carrier) (ml : r l (lists h A)) :
    ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ a, ListValue P t q l a := by
  obtain ⟨q,mq,qp,y,dec⟩ := u.dense p mp _ ((d.stage_carrier θ A).symm ▸ (listTag_mem h).2 ml)
  have f := u.forces_of_decides mq dec
  obtain ⟨a,_,e⟩ := list_sort u mq ml f
  subst y
  exact ⟨q,mq,qp,a,f⟩

end
end Cotorsion.GBC.Ineffable.Data
