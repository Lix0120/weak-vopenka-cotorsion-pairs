import WvpCpc.GBC.PIDForcedPairs

namespace Cotorsion.GBC.ForcingOrder
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G)
noncomputable section

namespace Generic

theorem member_val {z : g.Extension} {a : M} :
    g.member z (g.val a) ↔ ∃ y s, r (h.opair y s) a ∧ s ∈ G ∧ z=g.val y := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  constructor
  · rintro ⟨p,pg,mem⟩
    let A (t : M) := ∃ y s, r (h.opair y s) a ∧ r s P.carrier ∧ P.Le t s ∧ P.ForcesEq x y t
    have cA : {t | A t} ∈ classes := by
      apply h.exists_class
      apply h.exists_class
      let y := h.classMap_first.comp h h.classMap_second
      let t := h.classMap_first.comp h h.classMap_first
      exact h.class_conj ((y.pair h h.classMap_second).membership h (h.classMap_const _)) (h.class_conj
        (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
        ((t.pair h h.classMap_second).membership h (h.classMap_const _)) (P.atomicEquality.definable (h.classMap_const _) y t)))
    obtain ⟨t,tg,y,s,entry,ms,ts,eq⟩ := g.meets_below pg cA mem
    exact ⟨y,s,entry,g.up tg ms ts,g.val_eq.2 ⟨t,tg,eq⟩⟩
  · rintro ⟨y,s,entry,sg,eq⟩
    exact eq ▸ g.val_mem.2 ⟨s,sg,P.forcesMem_of_entry entry (g.typed sg) (g.typed sg) (P.refl _ (g.typed sg))⟩

theorem extensional (a b : g.Extension) (same : ∀ z, g.member z a ↔ g.member z b) : a=b := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  let φ : Elementary 0 2 := .all ((Elementary.mem 0 1).iff (.mem 0 2))
  let v : Fin 2 → M := ![x,y]
  have truth : φ.realize g.member Fin.elim0 (fun i => g.val (v i)) := by
    intro z
    exact (Elementary.realize_iff _ _ _ _ _).2 (same z)
  obtain ⟨p,pg,f⟩ := (g.forcing_theorem φ v).1 truth
  exact g.val_eq.2 ⟨p,pg,(P.forcesEq_ext (g.typed pg)).2 (fun z q mq qp => (P.forces_iff _ _ _ (g.typed pg)).1 (f z) q mq qp)⟩

theorem mem_check (C : P.CheckNames) {z : g.Extension} {a : M} :
    g.member z (g.val (C.name a)) ↔ ∃ y, r y a ∧ z=g.val (C.name y) := by
  rw [g.member_val]
  constructor
  · rintro ⟨b,s,ent,_,eq⟩
    obtain ⟨⟨v,mv,rfl⟩,_⟩ := (C.entries _ _ _).1 ent
    exact ⟨v,mv,eq⟩
  · rintro ⟨y,ma,eq⟩
    obtain ⟨s,sg⟩ := g.inhabited
    exact ⟨_,s,(C.entries _ _ _).2 ⟨⟨y,ma,rfl⟩,g.typed sg⟩,sg,eq⟩

theorem check_injective (C : P.CheckNames) : Function.Injective (fun x => g.val (C.name x)) := by
  intro x y eq
  obtain ⟨p,pg,f⟩ := g.val_eq.1 eq
  exact (P.forcesEq_check C (g.typed pg)).1 f

theorem empty : ∃ a : g.Extension, ∀ x, ¬g.member x a := by
  exact ⟨g.val h.emptySet,fun x mx => by
    obtain ⟨y,p,ent,_,_⟩ := g.member_val.1 mx
    exact h.not_mem_empty _ ent⟩

end Generic

variable (P)

def pairName (a b : M) := h.product (h.upair a b) P.carrier

theorem pairName_class {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) :
    h.ClassMap (fun t => P.pairName (a t) (b t)) := by
  have eq (t : M) : h.upair (a t) (b t) = h.unionPair (h.upair (a t) (a t)) (h.upair (b t) (b t)) := by
    apply h.extensional
    intro z
    simp [h.mem_unionPair]
  simp only [pairName,eq]
  exact h.classMap_product (h.classMap_unionPair (NaturalNumbers.singleton_class ca) (NaturalNumbers.singleton_class cb)) (h.classMap_const _)

namespace Generic
variable {P}

theorem val_pairName (a b : M) : PairSet g.member (g.val a) (g.val b) (g.val (P.pairName a b)) := by
  intro z
  rw [g.member_val]
  constructor
  · rintro ⟨y,s,mem,_,eq⟩
    exact (h.mem_upair.1 (h.pair_mem_product.1 mem).1).elim (fun e => Or.inl (e ▸ eq)) (fun e => Or.inr (e ▸ eq))
  · intro eq
    obtain ⟨s,sg⟩ := g.inhabited
    rcases eq with e|e
    · exact ⟨a,s,h.pair_mem_product.2 ⟨h.mem_upair.2 (Or.inl rfl),g.typed sg⟩,sg,e⟩
    · exact ⟨b,s,h.pair_mem_product.2 ⟨h.mem_upair.2 (Or.inr rfl),g.typed sg⟩,sg,e⟩

theorem pairing (a b : g.Extension) : ∃ t, PairSet g.member a b t := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  exact ⟨_,g.val_pairName x y⟩

theorem infinity (N : NaturalNumbers h) (C : P.CheckNames) :
    ∃ w e, (∀ z, ¬g.member z e) ∧ g.member e w ∧ ∀ x, g.member x w → ∃ y, g.member y w ∧
      ∀ z, g.member z y ↔ z=x ∨ g.member z x := by
  refine ⟨g.val (C.name N.set),g.val (C.name h.emptySet),fun z mz => ?_,(g.mem_check C).2 ⟨_,N.zero,rfl⟩,?_⟩
  · obtain ⟨x,mx,_⟩ := (g.mem_check C).1 mz
    exact h.not_mem_empty _ mx
  · intro x mx
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mx
    refine ⟨_,(g.mem_check C).2 ⟨_,N.succ mi,rfl⟩,fun z => ?_⟩
    rw [g.mem_check C,g.mem_check C]
    constructor
    · rintro ⟨j,mj,eq⟩
      exact ((h.mem_successor _ _).1 mj).elim (fun e => Or.inl (e ▸ eq)) (fun m => Or.inr ⟨j,m,eq⟩)
    · rintro (eq|⟨j,mj,eq⟩)
      · exact ⟨_,(h.mem_successor _ _).2 (Or.inl rfl),eq⟩
      · exact ⟨_,(h.mem_successor _ _).2 (Or.inr mj),eq⟩

end Generic
end
end Cotorsion.GBC.ForcingOrder
