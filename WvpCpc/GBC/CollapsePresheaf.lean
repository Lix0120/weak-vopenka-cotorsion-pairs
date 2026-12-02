import WvpCpc.GBC.GenericReverseSystem

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section

/-- A family in the disjoint union Hom(C,Hα) ⊔ ∐_{ξ<α} Inj(C,Hξ) over the collapse conditions.
The index α denotes the Hom summand. -/
structure CollapseFamily (α β : M) where
  domain : M → M
  tag : M → M
  map : M → M
  domain_class : h.ClassMap domain
  tag_class : h.ClassMap tag
  map_class : h.ClassMap map
  subset : ∀ p, r p (N.words (h.first (T.obj β))) → SubsetOf r (domain p) (h.first (T.obj β))
  covers : ∀ p, r p (N.words (h.first (T.obj β))) → SubsetOf r (h.range p) (domain p)
  stage : ∀ p, r p (N.words (h.first (T.obj β))) → r (tag p) α ∨ tag p=α
  hom : ∀ p, r p (N.words (h.first (T.obj β))) → L.Hom (L.induced (T.obj β) (domain p)) (T.obj (tag p)) (map p)
  injective : ∀ p, r p (N.words (h.first (T.obj β))) → r (tag p) α → Injection h (domain p) (h.first (T.obj (tag p))) (map p)
  grow : ∀ p, r p (N.words (h.first (T.obj β))) → ∀ q, r q (N.words (h.first (T.obj β))) → SubsetOf r p q → SubsetOf r (domain p) (domain q)
  sameTag : ∀ p, r p (N.words (h.first (T.obj β))) → ∀ q, r q (N.words (h.first (T.obj β))) → SubsetOf r p q → tag q=tag p
  agree : ∀ p, r p (N.words (h.first (T.obj β))) → ∀ q, r q (N.words (h.first (T.obj β))) → SubsetOf r p q →
    ∀ x, r x (domain p) → h.value (map q) x=h.value (map p) x

namespace CollapseFamily
variable {T} {α β : M} (F : T.CollapseFamily α β)

theorem constant_tag {p : M} (mp : r p (N.words (h.first (T.obj β)))) : F.tag p = F.tag h.emptySet :=
  F.sameTag _ (N.empty_word _) p mp (fun x mx => (h.not_mem_empty x mx).elim)

def partialMaps : L.PartialMaps (T.obj β) (T.obj (F.tag h.emptySet)) where
  domain := F.domain
  map := F.map
  domain_class := F.domain_class
  map_class := F.map_class
  subset := F.subset
  covers := F.covers
  hom p mp := F.constant_tag mp ▸ F.hom p mp
  grow := F.grow
  agree := F.agree

/-- In the collapse, the only thread is the restriction of the ground element g_{αβ}. -/
theorem unique_thread (oa : OrdinalIn r α) (ob : OrdinalIn r β)
    (increasing : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬ Injection h (h.first (T.obj j)) (h.first (T.obj i)) f) :
    (r α β ∨ α=β) ∧
        (∀ p, r p (N.words (h.first (T.obj β))) → F.tag p=α ∧
          ∀ x, r x (F.domain p) → h.value (F.map p) x = h.value (T.map α β) x) ∨
    r β α ∧
        (∀ p, r p (N.words (h.first (T.obj β))) → F.tag p=β ∧
          ∀ x, r x (F.domain p) → h.value (F.map p) x = x) := by
  let γ := F.tag h.emptySet
  have ga : r γ α ∨ γ=α := F.stage _ (N.empty_word _)
  have og := ga.elim (Model.ordinal_mem oa) (fun eq => eq ▸ oa)
  obtain ⟨gb,agree⟩ := T.collapse_agree og ob F.partialMaps
  rcases ga with small | eq
  · have mono : ∀ p, r p (N.words (h.first (T.obj β))) → Injection h (F.domain p) (h.first (T.obj γ)) (F.map p) := by
      intro p mp
      have tag : F.tag p=γ := F.constant_tag mp
      exact tag ▸ F.injective p mp (tag ▸ small)
    have same : γ=β := gb.resolve_left (fun smaller => increasing β ob γ smaller _
      (F.partialMaps.injective_ground (T.hom γ β ob gb) agree mono))
    refine Or.inr ⟨same ▸ small,fun p mp => ⟨(F.constant_tag mp).trans same,fun x mx => ?_⟩⟩
    have e : h.value (F.map p) x=h.value (T.map γ β) x := agree p mp x mx
    rw [same,T.map_id ob,h.identity_value (F.subset p mp x mx)] at e
    exact e
  · refine Or.inl ⟨eq ▸ gb,fun p mp => ⟨(F.constant_tag mp).trans eq,fun x mx => ?_⟩⟩
    exact (agree p mp x mx).trans (congrArg (fun i => h.value (T.map i β) x) eq)

end CollapseFamily
end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
