import WvpCpc.GBC.ClassSystemLimits

namespace Cotorsion.GBC.InternalModule.OrdinalSystem.Stages
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
variable {C : Fin 2 → Set M} {T : OrdinalSystem h R} (P : Stages T C)
noncomputable section

private def proj := P.restriction_choice.choose
private theorem proj_class : h.ClassMap P.proj := P.restriction_choice.choose_spec.1
private theorem proj_spec {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b) (ab : r a b ∨ a=b) :
    P.Restricts a b (P.proj (h.opair a b)) := P.restriction_choice.choose_spec.2 a b oa ob ab

private theorem ord_left {a b : M} (ob : OrdinalIn r b) (ab : r a b ∨ a=b) : OrdinalIn r a :=
  ab.elim (Model.ordinal_mem ob) (fun e => e ▸ ob)

private theorem trans_le {a b c : M} (oc : OrdinalIn r c) (bc : r b c ∨ b=c) (ab : r a b ∨ a=b) : r a c ∨ a=c := by
  rcases bc with bc | rfl
  · exact Or.inl (ab.elim (oc.1 b bc a) (fun e => e ▸ bc))
  · exact ab

/-- The inverse system of the limits Pα with the restriction maps. -/
def system : OrdinalSystem h R where
  obj := P.obj
  arrow := P.proj
  obj_class := P.obj_class
  arrow_class := P.proj_class
  module _ := P.module
  linear _ _ ob ab := (P.proj_spec (ord_left ob ab) ob ab).1
  identity a oa := by
    apply (P.restriction_unique oa oa (Or.inr rfl)).unique (P.proj_spec oa oa (Or.inr rfl))
    exact ⟨Linear.identity h _ (P.module oa),fun i _ x hx => congrArg _ (h.identity_value hx)⟩
  comp i j k ok jk ij x hx := by
    have oj := ord_left ok jk
    have oi := ord_left oj ij
    have u := P.proj_spec oj ok jk
    have v := P.proj_spec oi oj ij
    have w := P.proj_spec oi ok (trans_le ok jk ij)
    let f := P.proj (h.opair j k)
    let g := P.proj (h.opair i j)
    have cf : P.Restricts i k (h.compose f g) := by
      refine ⟨Linear.compose h (P.module ok) u.1 v.1,fun l hl y hy => ?_⟩
      rw [h.compose_value u.1.func hy]
      exact (v.2 l hl _ (h.value_mem u.1.func hy)).trans
        (u.2 l (indices_mono ((h.ordinal_subset oi oj).2 ij) _ hl) y hy)
    have eqn := (P.restriction_unique oi ok (trans_le ok jk ij)).unique cf w
    exact (h.compose_value (g:=g) u.1.func hx).symm.trans (congrArg (fun m => h.value m x) eqn)

theorem projection {a b : M} (ob : OrdinalIn r b) (ab : r a b ∨ a=b) :
    P.Restricts a b (P.system.map a b) := P.proj_spec (ord_left ob ab) ob ab

/-- The bonding maps from Aα to the factors give a homomorphism Aα → Pα. -/
theorem fromStage {a : M} (oa : OrdinalIn r a) :
    ∃ f, Linear h (R 0) (T.obj a) (P.obj a) f ∧ ∀ i, r i (indices h a) → ∀ x, r x (T.obj a 0) →
      h.value (P.leg a i) (h.value f x) = h.value (T.map i a) x := by
  obtain ⟨_,F,_,ev,_⟩ := (T.map_class h.classMap_id (h.classMap_const a)).onSet h (indices h a)
  have e (i : M) (hi : r i (indices h a)) : h.value F i = T.map i a := ev i hi
  have cone : (T.star a).IsCone h R (T.obj a) F := by
    refine ⟨fun i hi => ?_,fun i hi j hj edge x hx => ?_⟩
    · rw [T.star_stage hi,e _ hi]
      exact T.linear i a oa (index_le oa hi)
    · obtain ⟨rfl,_⟩ := T.star_edge.1 edge
      rw [T.star_arrow edge,e _ hi,e _ hj]
      have oj := index_ordinal oa hj
      exact T.comp _ j a oa (index_le oa hj) ((h.ordinal_subset h.empty_ordinal oj).1 (fun z hz => (h.not_mem_empty z hz).elim)) x hx
  obtain ⟨f,⟨hf,ef⟩,_⟩ := (P.limit a oa).2.2 (T.obj a) ((isModule_iff_rightModule h C R _).2 (T.module a oa)) F cone
  exact ⟨f,hf,fun i hi x hx => (ef i hi x hx).trans (congrArg (fun g => h.value g x) (e i hi))⟩

/-- A section of Pα₊₁ → Pα gives a forward homomorphism whose composite to A₀ is nonzero. -/
theorem no_section {a : M} (oa : OrdinalIn r a) (nonzero : ∃ x, r x (T.obj a 0) ∧ h.value (T.map h.emptySet a) x ≠ T.obj h.emptySet 1)
    (vanish : ∀ g, Linear h (R 0) (T.obj a) (T.obj (h.successor a)) g → ∀ x, r x (T.obj a 0) → h.value g x = T.obj (h.successor a) 1) :
    ¬ HasSection h C R (P.system.obj (h.successor a)) (P.system.obj a) (P.system.map a (h.successor a)) := by
  intro split
  obtain ⟨s,hs,es⟩ := (hasSection_iff h C).1 split
  obtain ⟨f,hf,ef⟩ := P.fromStage oa
  obtain ⟨x,hx,ne⟩ := nonzero
  let b := h.successor a
  have ob : OrdinalIn r b := h.successor_ordinal oa
  have ab : r a b := (h.mem_successor _ _).2 (Or.inl rfl)
  have ib : r b (indices h b) := succ_index ab
  have π := P.leg_linear ob ib
  have fs := Linear.compose h (T.module a oa) hf hs
  have g := Linear.compose h (T.module a oa) fs π
  have z := vanish _ g x hx
  rw [h.compose_value fs.func hx,h.compose_value hf.func hx] at z
  have fx := h.value_mem hf.func hx
  have sx := h.value_mem hs.func fx
  have res := (P.projection ob (Or.inl ab)).2 _ (zero_index a) _ sx
  rw [es _ fx] at res
  have zero_le : r h.emptySet b ∨ h.emptySet=b := (h.ordinal_subset h.empty_ordinal ob).1 (fun t ht => (h.not_mem_empty t ht).elim)
  apply ne
  calc
    _ = h.value (P.leg a h.emptySet) (h.value f x) := (ef _ (zero_index a) _ hx).symm
    _ = h.value (P.leg b h.emptySet) (h.value s (h.value f x)) := res
    _ = h.value (T.map h.emptySet b) (h.value (P.leg b b) (h.value s (h.value f x))) := (P.leg_root ob ib sx).symm
    _ = _ := (congrArg (h.value (T.map h.emptySet b)) z).trans ((T.linear _ b ob zero_le).map_zero h (T.module b ob) (T.module _ h.empty_ordinal))

end
end Cotorsion.GBC.InternalModule.OrdinalSystem.Stages
