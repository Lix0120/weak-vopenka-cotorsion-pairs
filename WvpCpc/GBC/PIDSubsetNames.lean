import WvpCpc.GBC.PIDCheckNames

namespace Cotorsion.GBC.ForcingOrder
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

theorem forcesMem_mono {a b p q : M} (mp : r p P.carrier) (mq : r q P.carrier) (qp : P.Le q p)
    (v : P.ForcesMem a b p) : P.ForcesMem a b q := fun t mt tq => v t mt (P.trans _ mt _ mq _ mp tq qp)

theorem forcesMem_of_dense {a b p : M} (dense : ∀ q, r q P.carrier → P.Le q p →
    ∃ s, r s P.carrier ∧ P.Le s q ∧ P.ForcesMem a b s) : P.ForcesMem a b p := by
  intro q mq qp
  obtain ⟨s,ms,sq,hit⟩ := dense q mq qp
  obtain ⟨t,mt,ts,good⟩ := hit s ms (P.refl s ms)
  exact ⟨t,mt,P.trans t mt s ms q mq ts sq,good⟩

namespace CheckNames
variable {P} (C : P.CheckNames)

def subsetName (d : M) := h.classImage ((h.classMap_first.comp h C.definable).pair h h.classMap_second) d

theorem subsetName_class : h.ClassMap C.subsetName := h.classMap_classImage _ h.classMap_id

theorem subsetName_entries {D d : M} (typed : SubsetOf r d (h.product D P.carrier)) {a p : M} :
    r (h.opair a p) (C.subsetName d) ↔ ∃ x, r x D ∧ C.name x=a ∧ r p P.carrier ∧ r (h.opair x p) d := by
  constructor
  · intro m
    obtain ⟨z,mz,eq⟩ := (h.mem_classImage _ _ _).1 m
    obtain ⟨x,mx,s,ms,rfl⟩ := h.mem_product.1 (typed _ mz)
    change h.opair (C.name (h.first (h.opair x s))) (h.second (h.opair x s))=h.opair a p at eq
    simp only [h.first_pair,h.second_pair] at eq
    obtain ⟨e,rfl⟩ := h.opair_inj eq
    exact ⟨x,mx,e,ms,mz⟩
  · rintro ⟨x,_,rfl,_,m⟩
    exact (h.mem_classImage _ _ _).2 ⟨_,m,by simp⟩

theorem forcesMem_subsetName {D d x p : M} (typed : SubsetOf r d (h.product D P.carrier)) :
    P.ForcesMem (C.name x) (C.subsetName d) p ↔
    ∀ q, r q P.carrier → P.Le q p → ∃ t, r t P.carrier ∧ P.Le t q ∧ ∃ s, r (h.opair x s) d ∧ P.Le t s := by
  constructor
  · intro f q mq qp
    obtain ⟨t,mt,tq,b,s,e,_,ts,eq⟩ := f q mq qp
    obtain ⟨y,_,rfl,_,entry⟩ := (C.subsetName_entries typed).1 e
    exact ⟨t,mt,tq,s,(P.forcesEq_check C mt).1 eq ▸ entry,ts⟩
  · intro f q mq qp
    obtain ⟨t,mt,tq,s,m,ts⟩ := f q mq qp
    obtain ⟨mx,ms⟩ := h.pair_mem_product.1 (typed _ m)
    exact ⟨t,mt,tq,_,s,(C.subsetName_entries typed).2 ⟨x,mx,rfl,ms,m⟩,ms,ts,(P.forcesEq_check C mt).2 rfl⟩

private theorem decisions_class (a : M) :
    {v | P.ForcesMem (C.name (h.first v)) a (h.second v)} ∈ classes :=
  P.forcesMem_class (h.classMap_first.comp h C.definable) (h.classMap_const a) h.classMap_second

def decisions (D a : M) := (h.separation _ (C.decisions_class a) (h.product D P.carrier)).choose

theorem decisions_typed (D a : M) : SubsetOf r (C.decisions D a) (h.product D P.carrier) :=
  fun _ m => ((h.separation _ (C.decisions_class a) _).choose_spec _ |>.1 m).1

theorem mem_decisions {x s D a : M} : r (h.opair x s) (C.decisions D a) ↔
    r x D ∧ r s P.carrier ∧ P.ForcesMem (C.name x) a s := by
  simp only [decisions,(h.separation _ (C.decisions_class a) _).choose_spec,h.pair_mem_product,Set.mem_setOf_eq,h.first_pair,h.second_pair,and_assoc]

/-- Every material name induces a nice name for its trace on a ground set. -/
theorem nice_restriction {D a x p : M} (mp : r p P.carrier) (mx : r x D) :
    P.ForcesMem (C.name x) (C.subsetName (C.decisions D a)) p ↔ P.ForcesMem (C.name x) a p := by
  rw [C.forcesMem_subsetName (C.decisions_typed D a)]
  constructor
  · intro all
    apply P.forcesMem_of_dense
    intro q mq qp
    obtain ⟨t,mt,tq,s,mem,ts⟩ := all q mq qp
    obtain ⟨_,ms,yes⟩ := C.mem_decisions.1 mem
    exact ⟨t,mt,tq,P.forcesMem_mono ms mt ts yes⟩
  · exact fun f q mq qp => ⟨q,mq,P.refl _ mq,p,C.mem_decisions.2 ⟨mx,mp,f⟩,qp⟩

end CheckNames

/-- A generic filter meets every dense subset of the forcing in the ground model. -/
structure Generic (G : Set M) : Prop where
  typed : ∀ {p}, p ∈ G → r p P.carrier
  inhabited : G.Nonempty
  up : ∀ {p q}, p ∈ G → r q P.carrier → P.Le p q → q ∈ G
  dir : ∀ {p q}, p ∈ G → q ∈ G → ∃ s ∈ G, P.Le s p ∧ P.Le s q
  meets : ∀ D, SubsetOf r D P.carrier → (∀ p, r p P.carrier → ∃ q, r q D ∧ P.Le q p) → ∃ q ∈ G, r q D

namespace Generic
variable {P G} (g : P.Generic G)

include g in
theorem meets_below {p : M} (pg : p ∈ G) {A : M → Prop} (cA : {q | A q} ∈ classes)
    (dense : ∀ q, r q P.carrier → P.Le q p → ∃ t, r t P.carrier ∧ P.Le t q ∧ A t) : ∃ t ∈ G, A t := by
  obtain ⟨D,mem⟩ := h.separation _ (h.class_neg (h.class_conj (h.class_neg cA) (P.compatible_class h.classMap_id (h.classMap_const p)))) P.carrier
  have md {s : M} : r s D ↔ r s P.carrier ∧ (A s ∨ ¬P.Compatible s p) := by
    rw [mem]
    change (_ ∧ ¬(¬A s ∧ P.Compatible s p)) ↔ _
    tauto
  obtain ⟨q,qg,mq⟩ := g.meets D (fun _ m => (md.1 m).1) (fun q mq => by
    by_cases compatible : P.Compatible q p
    · obtain ⟨u,mu,uq,up⟩ := compatible
      obtain ⟨t,mt,tu,yes⟩ := dense u mu up
      exact ⟨t,md.2 ⟨mt,Or.inl yes⟩,P.trans _ mt _ mu _ mq tu uq⟩
    · exact ⟨q,md.2 ⟨mq,Or.inr compatible⟩,P.refl _ mq⟩)
  obtain ⟨s,sg,sq,sp⟩ := g.dir qg pg
  exact ⟨q,qg,(md.1 mq).2.resolve_right (fun no => no ⟨s,g.typed sg,sq,sp⟩)⟩

include g in
/-- Membership in the evaluation of a nice name agrees with forced membership. -/
theorem subsetName_truth (C : P.CheckNames) {D d x : M} (typed : SubsetOf r d (h.product D P.carrier)) :
    (∃ p ∈ G, P.ForcesMem (C.name x) (C.subsetName d) p) ↔ ∃ s ∈ G, r (h.opair x s) d := by
  constructor
  · rintro ⟨p,pg,forced⟩
    let A (t : M) := ∃ s, r (h.opair x s) d ∧ P.Le t s
    have cA : {t | A t} ∈ classes := h.exists_class (h.class_conj
      (((h.classMap_const x).pair h h.classMap_second).membership h (h.classMap_const d))
      ((h.classMap_first.pair h h.classMap_second).membership h (h.classMap_const P.order)))
    obtain ⟨t,tg,s,ms,ts⟩ := g.meets_below pg cA ((C.forcesMem_subsetName typed).1 forced)
    exact ⟨s,g.up tg (h.pair_mem_product.1 (typed _ ms)).2 ts,ms⟩
  · rintro ⟨s,sg,m⟩
    exact ⟨s,sg,(C.forcesMem_subsetName typed).2 (fun q mq qs => ⟨q,mq,P.refl _ mq,s,m,qs⟩)⟩

end Generic
end
end Cotorsion.GBC.ForcingOrder
