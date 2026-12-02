import WvpCpc.GBC.PIDGenericModel
import WvpCpc.GBC.PIDForcedDescent

namespace Cotorsion.GBC.ForcingOrder.Generic
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (C : P.CheckNames)
noncomputable section

abbrev checked (x : M) : g.Extension := g.val (C.name x)

theorem checked_mem {x y : M} : g.member (g.checked C x) (g.checked C y) ↔ r x y := by
  rw [g.mem_check C]
  exact ⟨fun ⟨_,my,e⟩ => g.check_injective C e ▸ my,fun m => ⟨_,m,rfl⟩⟩

theorem checked_subset {x y : M} :
    SubsetOf g.member (g.checked C x) (g.checked C y) ↔ SubsetOf r x y := by
  constructor
  · intro sub a ma
    exact (g.checked_mem C).1 (sub _ ((g.checked_mem C).2 ma))
  · intro sub a ma
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 ma
    exact (g.checked_mem C).2 (sub i mi)

theorem checked_empty : g.checked C h.emptySet = g.extension_model.emptySet := by
  apply g.extensional
  intro z
  exact ⟨fun m => by obtain ⟨x,mx,_⟩ := (g.mem_check C).1 m; exact (h.not_mem_empty x mx).elim,
    fun m => (g.extension_model.not_mem_empty z m).elim⟩

theorem checked_pair (x y : M) :
    g.checked C (h.upair x y) = g.extension_model.upair (g.checked C x) (g.checked C y) := by
  apply g.extensional
  intro z
  rw [g.mem_check C,g.extension_model.mem_upair]
  constructor
  · rintro ⟨a,ma,eq⟩
    rcases h.mem_upair.1 ma with rfl|rfl
    · exact Or.inl eq
    · exact Or.inr eq
  · rintro (eq|eq)
    · exact ⟨x,h.mem_upair.2 (Or.inl rfl),eq⟩
    · exact ⟨y,h.mem_upair.2 (Or.inr rfl),eq⟩

theorem checked_opair (x y : M) :
    g.checked C (h.opair x y) = g.extension_model.opair (g.checked C x) (g.checked C y) := by
  simp only [Model.opair,g.checked_pair C]

theorem checked_unionPair (x y : M) :
    g.checked C (h.unionPair x y) = g.extension_model.unionPair (g.checked C x) (g.checked C y) := by
  apply g.extensional
  intro z
  rw [g.extension_model.mem_unionPair,g.mem_check C,g.mem_check C,g.mem_check C]
  simp only [h.mem_unionPair]
  constructor
  · rintro ⟨a,(mx|my),e⟩
    · exact Or.inl ⟨a,mx,e⟩
    · exact Or.inr ⟨a,my,e⟩
  · rintro (⟨a,mx,e⟩|⟨a,my,e⟩)
    · exact ⟨a,Or.inl mx,e⟩
    · exact ⟨a,Or.inr my,e⟩

theorem checked_successor (x : M) :
    g.checked C (h.successor x) = g.extension_model.successor (g.checked C x) := by
  apply g.extensional
  intro z
  rw [g.extension_model.mem_successor,g.mem_check C,g.mem_check C]
  simp only [h.mem_successor]
  constructor
  · rintro ⟨y,(rfl|my),eq⟩
    · exact Or.inl eq
    · exact Or.inr ⟨_,my,eq⟩
  · rintro (eq|⟨y,my,eq⟩)
    · exact ⟨_,Or.inl rfl,eq⟩
    · exact ⟨_,Or.inr my,eq⟩

theorem checked_product (x y : M) :
    g.checked C (h.product x y) = g.extension_model.product (g.checked C x) (g.checked C y) := by
  apply g.extensional
  intro z
  rw [g.extension_model.mem_product,g.mem_check C]
  constructor
  · rintro ⟨t,mt,rfl⟩
    obtain ⟨a,ma,b,mb,rfl⟩ := h.mem_product.1 mt
    exact ⟨_,(g.checked_mem C).2 ma,_,(g.checked_mem C).2 mb,g.checked_opair C a b⟩
  · rintro ⟨a,ma,b,mb,rfl⟩
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 ma
    obtain ⟨j,mj,rfl⟩ := (g.mem_check C).1 mb
    exact ⟨_,h.mem_product.2 ⟨i,mi,j,mj,rfl⟩,(g.checked_opair C i j).symm⟩

theorem checked_entry {f x y : M} :
    GraphEntry g.member (g.checked C f) (g.checked C x) (g.checked C y) ↔ GraphEntry r f x y := by
  rw [g.extension_model.graphEntry_iff,← g.checked_opair C,g.checked_mem,h.graphEntry_iff]

theorem checked_function {A B f : M} (ff : IsFunction r A B f) :
    IsFunction g.member (g.checked C A) (g.checked C B) (g.checked C f) := by
  let W := g.extension_model
  have pairs (z : g.Extension) (mz : g.member z (g.checked C f)) :
      ∃ i, r i A ∧ ∃ j, r j B ∧ GraphEntry r f i j ∧ z=W.opair (g.checked C i) (g.checked C j) := by
    obtain ⟨x,mx,rfl⟩ := (g.mem_check C).1 mz
    obtain ⟨i,j,mi,mj,e⟩ := ff.1 x mx
    exact ⟨i,mi,j,mj,⟨x,mx,e⟩,(congrArg (g.checked C) (h.ordered_iff.1 e)).trans (g.checked_opair C _ _)⟩
  constructor
  · intro z mz
    obtain ⟨i,mi,j,mj,_,e⟩ := pairs z mz
    exact ⟨_,_,(g.checked_mem C).2 mi,(g.checked_mem C).2 mj,W.ordered_iff.2 e⟩
  · intro x mx
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mx
    obtain ⟨j,mj,uniq⟩ := ff.2 i mi
    refine ⟨_,(g.checked_entry C).2 mj,?_⟩
    intro y my
    obtain ⟨v,_,w,_,ent,e⟩ := pairs _ (W.graphEntry_iff.1 my)
    obtain ⟨vi,yw⟩ := W.opair_inj e
    cases g.check_injective C vi
    exact yw.trans (congrArg (g.checked C) (uniq w ent))

theorem checked_value {A B f x : M} (ff : IsFunction r A B f) (mx : r x A) :
    g.extension_model.value (g.checked C f) (g.checked C x) = g.checked C (h.value f x) :=
  g.extension_model.value_eq_of_entry (g.checked_function C ff) ((g.checked_mem C).2 mx)
    ((g.checked_entry C).2 (h.entry_value ff mx))

theorem checked_omega (N : NaturalNumbers h) (L : NaturalNumbers g.extension_model) :
    g.checked C N.set = L.set := by
  let W := g.extension_model
  have sub := L.least _ (W.inductive_iff.2 ⟨g.checked_empty C ▸ (g.checked_mem C).2 N.zero,by
    intro x mx
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mx
    exact g.checked_successor C i ▸ (g.checked_mem C).2 (N.succ mi)⟩)
  have cases' : ∀ i, r i N.set → i=h.emptySet ∨ ∃ j, r j N.set ∧ i=h.successor j := by
    apply N.induction_class (P:={i | i=h.emptySet ∨ ∃ j, r j N.set ∧ i=h.successor j})
    · have ex : {i | ∃ j, r j N.set ∧ i=h.successor j} ∈ classes := h.exists_class
          (h.class_conj (h.classMap_second.membership h (h.classMap_const _))
            (h.classMap_first.equalizer h (h.classMap_second.comp h h.classMap_successor)))
      have neg := h.class_neg (h.class_conj (h.class_neg (h.classMap_id.equalizer h (h.classMap_const h.emptySet))) (h.class_neg ex))
      convert neg using 1
      ext i
      change (i=h.emptySet ∨ ∃ j, r j N.set ∧ i=h.successor j) ↔ ¬(i≠h.emptySet ∧ ¬∃ j, r j N.set ∧ i=h.successor j)
      constructor
      · exact fun d ⟨n,e⟩ => d.elim n e
      · intro n
        by_cases e : i=h.emptySet
        · exact Or.inl e
        · exact Or.inr (Classical.byContradiction (fun a => n ⟨e,a⟩))
    · exact Or.inl rfl
    · exact fun j mj _ => Or.inr ⟨j,mj,rfl⟩
  apply g.extensional
  intro z
  refine ⟨fun mz => ?_,sub z⟩
  by_contra no
  obtain ⟨u,mu,least⟩ := W.foundation _ ⟨_,W.mem_diffSet.2 ⟨mz,no⟩⟩
  obtain ⟨mu,out⟩ := W.mem_diffSet.1 mu
  obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mu
  rcases cases' i mi with rfl|⟨j,mj,rfl⟩
  · exact out (by change g.member (g.checked C h.emptySet) L.set; rw [g.checked_empty]; exact L.zero)
  · have jin : g.member (g.checked C j) L.set := by
      by_contra absent
      exact least _ ((g.checked_mem C).2 ((h.mem_successor _ _).2 (Or.inl rfl)))
        (W.mem_diffSet.2 ⟨(g.checked_mem C).2 mj,absent⟩)
    exact out (by change g.member (g.checked C (h.successor j)) L.set; rw [g.checked_successor]; exact L.succ jin)

end
end Cotorsion.GBC.ForcingOrder.Generic
