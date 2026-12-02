import WvpCpc.GBC.ISPRegular
import WvpCpc.GBC.WilsonRank

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def Small (h : Model r classes) (θ a : M) := ∃ k, r k θ ∧ CardLE h a k

def Hereditary (h : Model r classes) (θ x : M) := ∃ t, TransitiveSet r t ∧ r x t ∧ Small h θ t

theorem RankData.rank_cardLE (V : RankData h) {x t : M} (tr : TransitiveSet r t) (xt : r x t) :
    CardLE h (V.rank x) t := by
  let R := h.classImage V.rank_class t
  apply (CardLE.of_subset ?_).trans (show CardLE h R t from CardLE.image_le V.rank_class)
  intro α ax
  let B := h.diffSet R α
  have nx : ¬r (V.rank x) α := fun xa => h.mem_irrefl _ ((V.ordinal x).1 _ ax _ xa)
  obtain ⟨β,bB,least⟩ := h.foundation B ⟨_,h.mem_diffSet.2 ⟨(h.mem_classImage V.rank_class _ _).2 ⟨x,xt,rfl⟩,nx⟩⟩
  obtain ⟨br,ba⟩ := h.mem_diffSet.1 bB
  obtain ⟨y,yt,rfl⟩ := (h.mem_classImage V.rank_class _ _).1 br
  rcases h.ordinal_trichotomy (Model.ordinal_mem (V.ordinal x) ax) (V.ordinal y) with lt|eq|gt
  · obtain ⟨z,zy,az⟩ := (V.rank_spec y α).1 lt
    have zr : r (V.rank z) R := (h.mem_classImage V.rank_class _ _).2 ⟨z,tr y yt z zy,rfl⟩
    exfalso
    apply least _ (V.rank_mem zy) (h.mem_diffSet.2 ⟨zr,?_⟩)
    rintro za
    rcases az with az|az
    · exact h.mem_irrefl _ ((V.ordinal z).1 _ az _ za)
    · exact h.mem_irrefl _ (az ▸ za)
  · exact eq ▸ (h.mem_classImage V.rank_class _ _).2 ⟨y,yt,rfl⟩
  · exact (ba gt).elim

theorem hereditary_class (θ : M) : {x | Hereditary h θ x} ∈ classes := by
  apply h.exists_class
  have tr : {z | TransitiveSet r (h.second z)} ∈ classes := h.all_mem_class h.classMap_second
    (h.subset_class h.classMap_second (h.classMap_first.comp h h.classMap_second))
  apply h.class_conj tr
  apply h.class_conj (h.classMap_first.membership h h.classMap_second)
  exact h.exists_class (h.class_conj (h.classMap_second.membership h (h.classMap_const θ))
    (CardLE.definable (h.classMap_first.comp h h.classMap_second) h.classMap_second))

/-- H(θ) is a material set for every initial ordinal θ. -/
theorem hereditarySet_exists {θ : M} (ot : OrdinalIn r θ) (initial : ∀ i, r i θ → ¬CardLE h θ i) :
    ∃ A, ∀ z, r z A ↔ Hereditary h θ z := by
  obtain ⟨V⟩ := rankData_exists h
  obtain ⟨A,ma⟩ := h.separation _ (hereditary_class (h:=h) θ) (V.level θ)
  refine ⟨A,fun z => (ma z).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨T,tr,zt,k,mk,cnt⟩ := e
  have bnd := (V.rank_cardLE tr zt).trans cnt
  apply (V.mem_level ot).2
  rcases h.ordinal_trichotomy (V.ordinal z) ot with below|eq|above
  · exact below
  · exact (initial k mk (eq ▸ bnd)).elim
  · exact (initial k mk ((CardLE.of_subset ((V.ordinal z).1 _ above)).trans bnd)).elim

theorem hereditary_transitive {θ a y : M} (aH : Hereditary h θ a) (ya : r y a) : Hereditary h θ y := by
  obtain ⟨t,tr,at',sm⟩ := aH
  exact ⟨t,tr,tr a at' y ya,sm⟩

end
end Cotorsion.GBC.Wilson
