import WvpCpc.GBC.FiniteArguments

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {P : ForcingOrder h} {X Y d : M}
noncomputable section

/-- Below p, every decision of the value at x gives y. -/
def ForcesValue (P : ForcingOrder h) (d p x y : M) :=
  ∀ q, r q P.carrier → P.Le q p → ∀ z, Decides (h:=h) d q x z → z=y

theorem forcesValue_class (P : ForcingOrder h) (d : M) {p x y : M → M} (cp : h.ClassMap p) (cx : h.ClassMap x) (cy : h.ClassMap y) :
    {v | ForcesValue P d (p v) (x v) (y v)} ∈ classes := by
  apply h.all_mem_class (h.classMap_const _)
  apply h.implication_class ((h.classMap_second.pair h (h.classMap_first.comp h cp)).membership h (h.classMap_const _))
  let q := h.classMap_first.comp h h.classMap_second
  let base := h.classMap_first.comp h h.classMap_first
  have c := h.implication_class (((q.pair h (base.comp h cx)).pair h h.classMap_second).membership h (h.classMap_const d))
    (h.classMap_second.equalizer h (base.comp h cy))
  simpa only [Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair] using h.all_pairs_class c

namespace HomName
variable (u : L.HomName P X Y d)
include u

theorem forces_of_decides {p x y : M} (mp : r p P.carrier) (dec : Decides (h:=h) d p x y) : ForcesValue P d p x y :=
  fun q mq qp z dz => u.unique q x z y dz (u.mono _ mp _ mq qp _ _ dec)

omit u in
theorem forces_mono {p q x y : M} (mp : r p P.carrier) (mq : r q P.carrier) (qp : P.Le q p) (forced : ForcesValue P d p x y) :
    ForcesValue P d q x y := fun j mj jq => forced j mj (P.trans j mj q mq p mp jq qp)

theorem decides_below {p x y : M} (mp : r p P.carrier) (mx : r x (h.first X)) (f : ForcesValue P d p x y) :
    ∃ q, r q P.carrier ∧ P.Le q p ∧ Decides (h:=h) d q x y := by
  obtain ⟨q,mq,qp,z,dec⟩ := u.dense p mp x mx
  exact ⟨q,mq,qp,f q mq qp z dec ▸ dec⟩

theorem forced_value_mem {p x y : M} (mp : r p P.carrier) (mx : r x (h.first X)) (f : ForcesValue P d p x y) : r y (h.first Y) := by
  obtain ⟨_,_,_,dec⟩ := u.decides_below mp mx f
  exact (u.parts dec).2

theorem forced_unique {p x y z : M} (mp : r p P.carrier) (mx : r x (h.first X)) (f : ForcesValue P d p x y) (g : ForcesValue P d p x z) : y=z := by
  obtain ⟨q,mq,qp,dec⟩ := u.decides_below mp mx f
  exact g q mq qp y dec

theorem decide_tuple {n : ℕ} {p : M} {x y : Fin n → M} (mp : r p P.carrier) (mx : ∀ i, r (x i) (h.first X))
    (fs : ∀ i, ForcesValue P d p (x i) (y i)) : ∃ q, r q P.carrier ∧ P.Le q p ∧ ∀ i, Decides (h:=h) d q (x i) (y i) := by
  induction n generalizing p with
  | zero => exact ⟨p,mp,P.refl p mp,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨q,mq,qp,dec⟩ := ih (x:=Fin.tail x) (y:=Fin.tail y) mp (fun i => mx i.succ) (fun i => fs i.succ)
    obtain ⟨v,mv,vq,head⟩ := u.decides_below mq (mx 0) (forces_mono mp mq qp (fs 0))
    exact ⟨v,mv,P.trans _ mv _ mq _ mp vq qp,Fin.cases head (fun i => u.mono _ mq _ mv vq _ _ (dec i))⟩

theorem preserve_forced {n : ℕ} {p s : M} {x y : Fin n → M} (mp : r p P.carrier) (ms : r s L.symbols)
    (arity : h.value L.arity s=h.natOrdinal n) (mx : ∀ i, r (x i) (h.first X)) (rel : r (h.finFunction x) (relation (h:=h) X s))
    (fs : ∀ i, ForcesValue P d p (x i) (y i)) : r (h.finFunction y) (relation (h:=h) Y s) := by
  obtain ⟨_,mq,_,dec⟩ := u.decide_tuple mp mx fs
  exact u.preserve_finite mq ms arity rel dec

end HomName
end
end Cotorsion.GBC.RelationalLanguage
