import WvpCpc.GBC.PIDForcingRules
import WvpCpc.GBC.PIDGroundBound

namespace Cotorsion.GBC.ForcingOrder
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

theorem forcesMem_of_entry {a x s p : M} (m : r (h.opair x s) a) (ms : r s P.carrier) (mp : r p P.carrier)
    (ps : P.Le p s) : P.ForcesMem x a p := fun q mq qp =>
  ⟨q,mq,P.refl _ mq,x,s,m,ms,P.trans _ mq _ mp _ ms qp ps,P.forcesEq_refl _ _ mq⟩

theorem forcesEq_ext {a b p : M} (mp : r p P.carrier) :
    P.ForcesEq a b p ↔ ∀ x q, r q P.carrier → P.Le q p → (P.ForcesMem x a q ↔ P.ForcesMem x b q) := by
  constructor
  · intro eq x q mq qp
    have f := P.forcesEq_mono mp mq qp eq
    exact ⟨P.forcesMem_congr mq (P.forcesEq_refl _ _ mq) f,P.forcesMem_congr mq (P.forcesEq_refl _ _ mq) (P.forcesEq_symm mq f)⟩
  · intro all
    apply (P.atomicEquality.unfold_eq _ _ _ mp).2
    constructor
    · intro x s q ent ms mq qp qs
      have mem := (all x q mq qp).1 (P.forcesMem_of_entry ent ms mq qs)
      exact mem q mq (P.refl _ mq)
    · intro y s q ent ms mq qp qs
      have mem := (all y q mq qp).2 (P.forcesMem_of_entry ent ms mq qs)
      obtain ⟨t,mt,tq,x,u,e,mu,tu,eq⟩ := mem q mq (P.refl _ mq)
      exact ⟨t,mt,tq,x,u,e,mu,tu,P.forcesEq_symm mt eq⟩

theorem forcesMem_check_upair (C : P.CheckNames) {x a b p : M} :
    P.ForcesMem x (C.name (h.upair a b)) p ↔ ∀ q, r q P.carrier → P.Le q p →
      ∃ t, r t P.carrier ∧ P.Le t q ∧ (P.ForcesEq x (C.name a) t ∨ P.ForcesEq x (C.name b) t) := by
  constructor
  · intro f q mq qp
    obtain ⟨t,mt,tq,y,s,entry,_,_,eq⟩ := f q mq qp
    obtain ⟨⟨z,mz,rfl⟩,_⟩ := (C.entries _ _ _).1 entry
    exact ⟨t,mt,tq,(h.mem_upair.1 mz).elim (fun e => Or.inl (e ▸ eq)) (fun e => Or.inr (e ▸ eq))⟩
  · intro f q mq qp
    obtain ⟨t,mt,tq,eq⟩ := f q mq qp
    rcases eq with yes|yes
    · exact ⟨t,mt,tq,C.name a,t,(C.entries _ _ _).2 ⟨⟨a,h.mem_upair.2 (Or.inl rfl),rfl⟩,mt⟩,mt,P.refl _ mt,yes⟩
    · exact ⟨t,mt,tq,C.name b,t,(C.entries _ _ _).2 ⟨⟨b,h.mem_upair.2 (Or.inr rfl),rfl⟩,mt⟩,mt,P.refl _ mt,yes⟩

theorem forces_unordered (C : P.CheckNames) {n : ℕ} (v : Fin n → M) (i j k : Fin n) {a b p : M}
    (mp : r p P.carrier) (ea : P.ForcesEq (v i) (C.name a) p) (eb : P.ForcesEq (v j) (C.name b) p) :
    P.Forces (.unordered i j k) v p ↔ P.ForcesEq (v k) (C.name (h.upair a b)) p := by
  rw [P.forcesEq_ext mp]
  let F : Elementary 0 (n+1) := (.eq 0 i.succ : Elementary 0 _).disj (.eq 0 j.succ)
  have disj (x q : M) (mq : r q P.carrier) (qp : P.Le q p) :
      P.Forces F (Fin.cons x v) q ↔ P.ForcesMem x (C.name (h.upair a b)) q := by
    dsimp only [F]
    rw [P.forcesMem_check_upair C,P.forces_disj]
    have conv {t : M} (mt : r t P.carrier) (tq : P.Le t q) (w u : M) (wu : P.ForcesEq w u p) :
        P.ForcesEq x w t ↔ P.ForcesEq x u t := by
      have m := P.forcesEq_mono mp mt (P.trans _ mt _ mq _ mp tq qp) wu
      exact ⟨fun e => P.forcesEq_trans mt e m,fun e => P.forcesEq_trans mt e (P.forcesEq_symm mt m)⟩
    refine forall_congr' (fun s => imp_congr_right (fun ms => imp_congr_right (fun sq => exists_congr (fun t =>
      and_congr_right (fun mt => and_congr_right (fun ts => ?_))))))
    have tq := P.trans _ mt _ ms _ mq ts sq
    exact or_congr (conv mt tq _ _ ea) (conv mt tq _ _ eb)
  change (∀ x, P.Forces ((Elementary.mem 0 k.succ).iff F) (Fin.cons x v) p) ↔ _
  constructor
  · intro f x q mq qp
    exact ((P.forces_iff _ _ _ mp).1 (f x) q mq qp).trans (disj x q mq qp)
  · intro f x
    exact (P.forces_iff _ _ _ mp).2 (fun q mq qp => (f x q mq qp).trans (disj x q mq qp).symm)

theorem forces_ordered (C : P.CheckNames) {n : ℕ} (v : Fin n → M) (i j k : Fin n) {a b p : M}
    (mp : r p P.carrier) (ea : P.ForcesEq (v i) (C.name a) p) (eb : P.ForcesEq (v j) (C.name b) p) :
    P.Forces (.ordered i j k) v p ↔ P.ForcesEq (v k) (C.name (h.opair a b)) p := by
  constructor
  · intro f
    apply P.forcesEq_of_dense mp
    intro q mq qp
    obtain ⟨t,mt,tq,x,ex⟩ := (P.forces_ex _ _).1 f q mq qp
    obtain ⟨s,ms,st,y,con⟩ := (P.forces_ex _ _).1 ex t mt (P.refl _ mt)
    obtain ⟨xx,rest⟩ := (P.forces_conj _ _ _ ms).1 con
    obtain ⟨xy,last⟩ := (P.forces_conj _ _ _ ms).1 rest
    have sq := P.trans _ ms _ mt _ mq st tq
    have sp := P.trans _ ms _ mq _ mp sq qp
    have ax := P.forcesEq_mono mp ms sp ea
    have ay := P.forcesEq_mono mp ms sp eb
    let v' : Fin (n+2) → M := Fin.cons y (Fin.cons x v)
    have sx := (P.forces_unordered C v' i.succ.succ i.succ.succ 1 ms ax ax).1 xx
    have sy := (P.forces_unordered C v' i.succ.succ j.succ.succ 0 ms ax ay).1 xy
    exact ⟨s,ms,sq,(P.forces_unordered C v' 1 0 k.succ.succ ms sx sy).1 last⟩
  · intro e
    let x := C.name (h.upair a a)
    let y := C.name (h.upair a b)
    apply P.exists_of_forces _ _ x mp
    apply P.exists_of_forces _ _ y mp
    apply (P.forces_conj _ _ _ mp).2
    let v' : Fin (n+2) → M := Fin.cons y (Fin.cons x v)
    have xx := P.forcesEq_refl x _ mp
    have yy := P.forcesEq_refl y _ mp
    exact ⟨(P.forces_unordered C v' i.succ.succ i.succ.succ 1 mp ea ea).2 xx,(P.forces_conj _ _ _ mp).2
      ⟨(P.forces_unordered C v' i.succ.succ j.succ.succ 0 mp ea eb).2 yy,(P.forces_unordered C v' 1 0 k.succ.succ mp xx yy).2 e⟩⟩

theorem forces_entry (C : P.CheckNames) {n : ℕ} (v : Fin n → M) (f i j : Fin n) {a b p : M}
    (mp : r p P.carrier) (ea : P.ForcesEq (v i) (C.name a) p) (eb : P.ForcesEq (v j) (C.name b) p) :
    P.Forces (.entry f i j) v p ↔ C.ValueAt (v f) a b p := by
  constructor
  · intro ex
    apply P.forcesMem_of_dense
    intro q mq qp
    obtain ⟨t,mt,tq,z,con⟩ := (P.forces_ex _ _).1 ex q mq qp
    have tp := P.trans _ mt _ mq _ mp tq qp
    obtain ⟨m,ord⟩ := (P.forces_conj _ _ _ mt).1 con
    have eq := (P.forces_ordered C (Fin.cons z v) i.succ j.succ 0 mt (P.forcesEq_mono mp mt tp ea) (P.forcesEq_mono mp mt tp eb)).1 ord
    exact ⟨t,mt,tq,P.forcesMem_congr mt eq (P.forcesEq_refl _ _ mt) m⟩
  · intro m
    let z := C.name (h.opair a b)
    apply P.exists_of_forces _ _ z mp
    exact (P.forces_conj _ _ _ mp).2 ⟨m,(P.forces_ordered C (Fin.cons z v) i.succ j.succ 0 mp ea eb).2 (P.forcesEq_refl _ _ mp)⟩

end
end Cotorsion.GBC.ForcingOrder
