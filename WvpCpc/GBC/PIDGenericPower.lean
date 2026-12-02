import WvpCpc.GBC.PIDGenericSets

namespace Cotorsion.GBC.ForcingOrder
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

/-- A name with entries in U × P satisfying a ground class predicate. -/
def nameOf (U : M) {T : M → M → Prop} (cl : {v | T (h.first v) (h.second v)} ∈ classes) :=
  (h.separation _ cl (h.product U P.carrier)).choose

theorem nameOf_entries (U : M) {T : M → M → Prop} (cl : {v | T (h.first v) (h.second v)} ∈ classes) {x p : M} :
    r (h.opair x p) (P.nameOf U cl) ↔ r x U ∧ r p P.carrier ∧ T x p := by
  simp only [nameOf,(h.separation _ cl _).choose_spec,h.pair_mem_product,Set.mem_setOf_eq,h.first_pair,h.second_pair,and_assoc]

theorem Generic.member_nameOf {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (U : M) {T : M → M → Prop}
    (cl : {v | T (h.first v) (h.second v)} ∈ classes) {x : g.Extension} :
    g.member x (g.val (P.nameOf U cl)) ↔ ∃ y, r y U ∧ x=g.val y ∧ ∃ p ∈ G, T y p := by
  rw [g.member_val]
  constructor
  · rintro ⟨y,s,entry,sg,eq⟩
    obtain ⟨my,_,pred⟩ := (P.nameOf_entries U cl).1 entry
    exact ⟨y,my,eq,s,sg,pred⟩
  · rintro ⟨y,my,eq,s,sg,pred⟩
    exact ⟨y,s,(P.nameOf_entries U cl).2 ⟨my,g.typed sg,pred⟩,sg,eq⟩

def ForcesSubset (a b p : M) := ∀ x q, r q P.carrier → P.Le q p → P.ForcesMem x a q → P.ForcesMem x b q

theorem forces_subset_formula {n : ℕ} (v : Fin n → M) (i j : Fin n) {p : M} :
    P.Forces (.subsetOf i j) v p ↔ P.ForcesSubset (v i) (v j) p := Iff.rfl

theorem forcesSubset_class {a b p : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) (cp : h.ClassMap p) :
    {s | P.ForcesSubset (a s) (b s) (p s)} ∈ classes := by
  let v : Fin 2 → M → M := ![a,b]
  have cl := P.forces_class (.subsetOf 0 1) v (fun i => by fin_cases i <;> assumption) cp
  exact cl

theorem generic_subset {P : ForcingOrder h} {G : Set M} (g : P.Generic G) {a b : M} :
    SubsetOf g.member (g.val a) (g.val b) ↔ ∃ p ∈ G, P.ForcesSubset a b p := by
  exact g.forcing_theorem (.subsetOf 0 1) ![a,b]

private theorem restricted_class (a : M) : {v | P.ForcesMem (h.first v) a (h.second v)} ∈ classes :=
  P.forcesMem_class h.classMap_first (h.classMap_const _) h.classMap_second

def restrictionName (U a : M) := P.nameOf U (T:=fun x p => P.ForcesMem x a p) (P.restricted_class a)

theorem restriction_typed (U a : M) : SubsetOf r (P.restrictionName U a) (h.product U P.carrier) :=
  fun _ m => ((h.separation _ (P.restricted_class a) _).choose_spec _ |>.1 m).1

theorem restriction_entries {U a x p : M} :
    r (h.opair x p) (P.restrictionName U a) ↔ r x U ∧ r p P.carrier ∧ P.ForcesMem x a p :=
  P.nameOf_entries U (T:=fun x p => P.ForcesMem x a p) (P.restricted_class a)

theorem forces_restriction_subset (U a p : M) : P.ForcesSubset (P.restrictionName U a) a p := by
  intro x q mq _ mem
  apply P.forcesMem_of_dense
  intro s ms sq
  obtain ⟨t,mt,ts,y,v,e,mv,tv,eq⟩ := mem s ms sq
  have yes := (P.restriction_entries.1 e).2.2
  exact ⟨t,mt,ts,P.forcesMem_congr mt (P.forcesEq_symm mt eq) (P.forcesEq_refl _ _ mt) (P.forcesMem_mono mv mt tv yes)⟩

theorem forces_restriction_eq {a b p : M} (mp : r p P.carrier) (sub : P.ForcesSubset b a p) :
    P.ForcesEq b (P.restrictionName (h.domain a) b) p := by
  apply (P.forcesEq_ext mp).2
  intro x q mq qp
  refine ⟨fun xb => ?_,P.forces_restriction_subset _ _ p x q mq qp⟩
  have xa := sub x q mq qp xb
  intro s ms sq
  obtain ⟨t,mt,ts,y,u,entry,_,_,eq⟩ := xa s ms sq
  have ya := h.mem_domain.2 ⟨_,h.graphEntry_iff.2 entry⟩
  have tq := P.trans _ mt _ ms _ mq ts sq
  have yes := P.forcesMem_congr mt eq (P.forcesEq_refl _ _ mt) (P.forcesMem_mono mq mt tq xb)
  exact ⟨t,mt,ts,y,t,P.restriction_entries.2 ⟨ya,mt,yes⟩,mt,P.refl _ mt,eq⟩

def powersetName (a : M) :=
  P.nameOf (T:=fun x p => P.ForcesSubset x a p) (h.powerSet (h.product (h.domain a) P.carrier)) (P.forcesSubset_class h.classMap_first (h.classMap_const a) h.classMap_second)

theorem Generic.powerSet {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (X : g.Extension) :
    ∃ W, ∀ z, g.member z W ↔ SubsetOf g.member z X := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep X
  refine ⟨g.val (P.powersetName a),fun z => ?_⟩
  rw [powersetName,g.member_nameOf]
  constructor
  · rintro ⟨z,_,rfl,s,sg,yes⟩
    exact (generic_subset g).2 ⟨s,sg,yes⟩
  · intro sub
    obtain ⟨b,rfl⟩ := Quotient.exists_rep z
    obtain ⟨p,pg,yes⟩ := (generic_subset g).1 sub
    let U := h.domain a
    have eq := P.forces_restriction_eq (g.typed pg) yes
    have sub' : P.ForcesSubset (P.restrictionName U b) a p := fun x t mt tp m =>
      yes x t mt tp (P.forces_restriction_subset U b p x t mt tp m)
    exact ⟨_,(h.mem_powerSet _ _).2 (P.restriction_typed U b),g.val_eq.2 ⟨p,pg,eq⟩,p,pg,sub'⟩

end
end Cotorsion.GBC.ForcingOrder
