import WvpCpc.GBC.PIDGenericChoice

namespace Cotorsion.GBC.ForcingOrder.Generic
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G)
noncomputable section

theorem union (X : g.Extension) : ∃ s, ∀ y, g.member y s ↔ ∃ z, g.member z X ∧ g.member y z := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep X
  let U := h.unionSet (h.classImage h.classMap_domain (h.domain a))
  let cond (y p : M) := ∃ b, r b (h.domain a) ∧ P.ForcesMem b a p ∧ P.ForcesMem y b p
  have ctest : {v | cond (h.first v) (h.second v)} ∈ classes := by
    apply h.exists_class
    let y := h.classMap_first.comp h h.classMap_first
    let p := h.classMap_first.comp h h.classMap_second
    exact h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
      (P.forcesMem_class h.classMap_second (h.classMap_const _) p) (P.forcesMem_class y h.classMap_second p))
  refine ⟨g.val (P.nameOf (T:=cond) U ctest),fun y => ?_⟩
  rw [g.member_nameOf]
  constructor
  · rintro ⟨v,_,rfl,p,pg,b,_,ba,vb⟩
    exact ⟨g.val b,g.val_mem.2 ⟨p,pg,ba⟩,g.val_mem.2 ⟨p,pg,vb⟩⟩
  · rintro ⟨z,za,yz⟩
    obtain ⟨b,q,ba,qg,rfl⟩ := g.member_val.1 za
    obtain ⟨v,s,vb,sg,rfl⟩ := g.member_val.1 yz
    obtain ⟨t,tg,tq,ts⟩ := g.dir qg sg
    have mb := h.mem_domain.2 ⟨_,h.graphEntry_iff.2 ba⟩
    exact ⟨v,(h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage h.classMap_domain _ _).2 ⟨b,mb,rfl⟩,h.mem_domain.2 ⟨_,h.graphEntry_iff.2 vb⟩⟩,
      rfl,t,tg,b,mb,P.forcesMem_of_entry ba (g.typed qg) (g.typed tg) tq,P.forcesMem_of_entry vb (g.typed sg) (g.typed tg) ts⟩

/-- A set-forcing generic extension of a material GBC model satisfies GBC. -/
theorem extension_model : Model g.member g.extensionClasses := by
  obtain ⟨L⟩ := globalOrder_exists h
  obtain ⟨N⟩ := naturalNumbers_exist h
  exact {
    extensional := g.extensional
    empty := g.empty
    pairing := g.pairing
    union := g.union
    powerset := g.powerSet
    infinity := g.infinity N P.checkNames
    foundation := ClassName.foundation (P:=P) (g:=g) (L:=L)
    comprehension := g.comprehension
    separation := fun _ cl x => g.separation cl x
    replacement := fun _ cl x => g.replacement cl x
    globalChoice := ⟨g.classVal (ClassName.choice P L),⟨_,rfl⟩,ClassName.globalChoice (P:=P) (g:=g) (L:=L)⟩ }

end
end Cotorsion.GBC.ForcingOrder.Generic
