import WvpCpc.GBC.Hartogs
import WvpCpc.GBC.IneffableFamily

namespace Cotorsion.GBC.Wilson.ModelOps
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The Hartogs ordinal of an infinite ordinal is a regular cardinal. -/
theorem hartogs_regular (N : NaturalNumbers h) {κ θ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (large : ¬CardLE h θ κ) (small : ∀ i, r i θ → CardLE h i κ) : MaterialIneffable.Regular h θ := by
  intro μ mμ f ff cof
  let F := h.value f
  let cF : h.ClassMap F := (h.classMap_const f).apply h h.classMap_id
  have size := CardLE.indexed_union N cF ok inf (small μ mμ) (fun i mi => small (F i) (h.value_mem ff mi))
  apply large ((CardLE.of_subset ?_).trans size)
  intro z mz
  obtain ⟨i,mi,zi⟩ := cof z mz
  exact (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cF _ _).2 ⟨i,mi,rfl⟩,zi⟩

/-- There are arbitrarily large regular cardinals above the cardinality of a given set. -/
theorem regular_above (N : NaturalNumbers h) (X μ : M) (om : OrdinalIn r μ) :
    ∃ θ, OrdinalIn r θ ∧ r μ θ ∧ r N.set θ ∧ (∀ i, r i θ → ¬CardLE h θ i) ∧ MaterialIneffable.Regular h θ ∧
      ∃ k, r k θ ∧ CardLE h X k := by
  obtain ⟨a,_,oa,onto⟩ := enumeration_exists h X
  obtain ⟨_,inj,_⟩ := onto.section_injection
  let b := h.unionPair a μ
  let κ := h.unionPair b N.set
  have ordUnion {x y : M} (ox : OrdinalIn r x) (oy : OrdinalIn r y) : OrdinalIn r (h.unionPair x y) := by
    have inc {s t : M} (st : SubsetOf r s t) : h.unionPair s t=t :=
      h.extensional _ _ (fun z => h.mem_unionPair.trans ⟨fun m => m.elim (st z) id,Or.inr⟩)
    have dec {s t : M} (ts : SubsetOf r t s) : h.unionPair s t=s :=
      h.extensional _ _ (fun z => h.mem_unionPair.trans ⟨fun m => m.elim id (ts z),Or.inl⟩)
    rcases h.ordinal_trichotomy ox oy with l|e|g
    · rw [inc (oy.1 _ l)]; exact oy
    · subst y; rw [inc (show SubsetOf r x x from fun _ m => m)]; exact ox
    · rw [dec (ox.1 _ g)]; exact ox
  have ok := ordUnion (ordUnion oa om) N.ordinal
  have inf : SubsetOf r N.set κ := fun _ m => h.mem_unionPair.2 (Or.inr m)
  have mk : SubsetOf r μ κ := fun _ m => h.mem_unionPair.2 (Or.inl (h.mem_unionPair.2 (Or.inr m)))
  have ak : SubsetOf r a κ := fun _ m => h.mem_unionPair.2 (Or.inl (h.mem_unionPair.2 (Or.inl m)))
  obtain ⟨θ,ot,large,small⟩ := hartogs_exists h κ
  have below {y : M} (oy : OrdinalIn r y) (yk : SubsetOf r y κ) : r y θ := by
    rcases h.ordinal_trichotomy oy ot with l|e|g
    · exact l
    · exact (large (CardLE.of_subset (e ▸ yk))).elim
    · exact (large (CardLE.of_subset (fun z mz => yk z (oy.1 _ g _ mz)))).elim
  exact ⟨θ,ot,below om mk,below N.ordinal inf,fun i mi le => large (le.trans (small i mi)),
    hartogs_regular N ok inf large small,a,below oa ak,_,inj⟩

end
end Cotorsion.GBC.Wilson.ModelOps
