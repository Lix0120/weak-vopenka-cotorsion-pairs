import WvpCpc.GBC.GameHull

namespace Cotorsion.GBC.MaterialIneffable
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
noncomputable section

def Unbounded (r : M → M → Prop) (κ S : M) : Prop :=
  ∀ η, r η κ → ∃ ξ, r ξ S ∧ r η ξ

structure Club (h : Model r classes) (κ D : M) : Prop where
  below : SubsetOf r D κ
  unbounded : Unbounded r κ D
  closed : ∀ ξ, r ξ κ → ξ ≠ h.emptySet →
    (∀ η, r η ξ → ∃ d, r d D ∧ r η d ∧ r d ξ) → r ξ D

def Stationary (h : Model r classes) (κ S : M) : Prop :=
  ∀ D, Club h κ D → ∃ ξ, r ξ S ∧ r ξ D

def IsList (h : Model r classes) (κ S l : M) : Prop :=
  IsFunction r S (h.powerSet κ) l ∧ ∀ ξ, r ξ S → SubsetOf r (h.value l ξ) ξ

def ListProperty (h : Model r classes) (κ F : M) : Prop :=
  ∀ S, r S F → ∀ l, IsList h κ S l →
    ∃ B, SubsetOf r B κ ∧ ∃ H, r H F ∧ ∀ ξ, r ξ H → r ξ S ∧ h.value l ξ = h.interSet B ξ

structure Family (h : Model r classes) (κ F : M) : Prop where
  below : ∀ ⦃S⦄, r S F → SubsetOf r S κ
  upward : ∀ ⦃S T⦄, r S F → SubsetOf r S T → SubsetOf r T κ → r T F
  stationary : ∀ ⦃S⦄, r S F → Stationary h κ S
  remove_zero : ∀ ⦃S⦄, r S F → r (h.diffSet S (h.upair h.emptySet h.emptySet)) F
  lists : ListProperty h κ F

def Regular (h : Model r classes) (κ : M) : Prop :=
  ∀ μ, r μ κ → ∀ f, IsFunction r μ κ f → ¬∀ ξ, r ξ κ → ∃ i, r i μ ∧ r ξ (h.value f i)

def CompletelyIneffable {h : Model r classes} (N : NaturalNumbers h) (κ S : M) : Prop :=
  OrdinalIn r κ ∧ r N.set κ ∧ (∀ μ, r μ κ → ¬CardLE h κ μ) ∧ Regular h κ ∧
  ∃ F, Family h κ F ∧ r S F

structure ListFamily (h : Model r classes) (κ F : M) : Prop where
  univ : r κ F
  empty : ¬r h.emptySet F
  below : ∀ ⦃S⦄, r S F → SubsetOf r S κ
  upward : ∀ ⦃S T⦄, r S F → SubsetOf r S T → SubsetOf r T κ → r T F
  tail : ∀ ⦃S⦄, r S F → ∀ η, r η κ → r (h.diffSet S (h.successor η)) F
  lists : ListProperty h κ F

namespace ListFamily
variable {h : Model r classes} {κ F : M} (L : ListFamily h κ F)

include L

theorem nonempty {S : M} (hs : r S F) : ∃ ξ, r ξ S := by
  by_contra! ne
  have e : S = h.emptySet := h.extensional _ _ (fun x => iff_of_false (ne x) (h.not_mem_empty x))
  exact L.empty (e ▸ hs)

omit L in
private theorem above {x η : M} (ok : OrdinalIn r κ) (hx : r x κ) (he : r η κ)
    (hn : ¬r x (h.successor η)) : r η x := by
  rcases h.ordinal_trichotomy (Model.ordinal_mem ok hx) (Model.ordinal_mem ok he) with a|a|a
  · exact (hn ((h.mem_successor _ _).2 (Or.inr a))).elim
  · exact (hn ((h.mem_successor _ _).2 (Or.inl a))).elim
  · exact a

theorem unbounded (ok : OrdinalIn r κ) {S : M} (hs : r S F) : Unbounded r κ S := by
  intro η he
  obtain ⟨x,hx⟩ := L.nonempty (L.tail hs η he)
  obtain ⟨xs,hn⟩ := h.mem_diffSet.1 hx
  exact ⟨x,xs,above ok (L.below hs _ xs) he hn⟩

/-- The singleton list of a regressive class function on S. -/
theorem regressive (ok : OrdinalIn r κ) {S : M} (hs : r S F) {f : M → M} (cf : h.ClassMap f)
    (reg : ∀ ξ, r ξ S → r (f ξ) ξ) :
    ∃ η, r η κ ∧ ∃ H, r H F ∧ ∀ ξ, r ξ H → r ξ S ∧ f ξ = η := by
  obtain ⟨_,l,fl,ev,_⟩ := (NaturalNumbers.singleton_class cf).onSet h S
  have sub (x : M) (hx : r x S) : SubsetOf r (h.value l x) x := by
    rw [ev x hx]
    exact fun y hy => (or_self_iff.1 (h.mem_upair.1 hy)) ▸ reg x hx
  have ll : IsList h κ S l := ⟨h.IsFunction_of_values fl (fun x hx => (h.mem_powerSet _ _).2
    (fun y hy => ok.1 x (L.below hs _ hx) _ (sub x hx y hy))),sub⟩
  obtain ⟨B,_,H,hH,agree⟩ := L.lists S hs l ll
  obtain ⟨x₀,h₀⟩ := L.nonempty hH
  have eqn {x : M} (hx : r x H) : h.upair (f x) (f x) = h.interSet B x :=
    (ev _ (agree _ hx).1).symm.trans (agree _ hx).2
  have increasing {x y : M} (hx : r x H) (hy : r y H) (xy : r x y) : f x = f y := by
    have mem : r (f x) (h.interSet B x) := (eqn hx) ▸ h.mem_upair.2 (Or.inl rfl)
    have fy : r (f x) (h.interSet B y) := h.mem_interSet.2 ⟨(h.mem_interSet.1 mem).1,
      (Model.ordinal_mem ok (L.below hH _ hy)).1 x xy _ (reg x (agree _ hx).1)⟩
    exact or_self_iff.1 (h.mem_upair.1 ((eqn hy).symm ▸ fy))
  refine ⟨f x₀,ok.1 x₀ (L.below hH _ h₀) _ (reg x₀ (agree _ h₀).1),H,hH,fun x hx => ⟨(agree _ hx).1,?_⟩⟩
  rcases h.ordinal_trichotomy (Model.ordinal_mem ok (L.below hH _ hx))
    (Model.ordinal_mem ok (L.below hH _ h₀)) with lt|e|gt
  · exact increasing hx h₀ lt
  · exact congrArg f e
  · exact (increasing h₀ hx gt).symm

theorem regular (ok : OrdinalIn r κ) : Regular h κ := by
  intro μ hk f ff cof
  let S := h.diffSet κ (h.successor μ)
  have hs : r S F := L.tail L.univ _ hk
  let C := {p | r (h.second p) μ ∧ r (h.first p) (h.value f (h.second p))}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const μ))
    (h.classMap_first.membership h ((h.classMap_const f).apply h h.classMap_second))
  obtain ⟨g,cg,pick⟩ := h.choiceMap cc
  have rel (x i : M) : Rel r C x i ↔ r i μ ∧ r x (h.value f i) := by simp [C,h.rel_iff]
  have bound {x : M} (hx : r x S) : r (g x) μ ∧ r x (h.value f (g x)) := by
    obtain ⟨i,hi,xi⟩ := cof x (h.mem_diffSet.1 hx).1
    exact (rel x _).1 (pick x ⟨i,(rel x i).2 ⟨hi,xi⟩⟩)
  obtain ⟨η,_,H,hH,constant⟩ := L.regressive ok hs cg (fun x hx =>
    (Model.ordinal_mem ok (h.mem_diffSet.1 hx).1).1 _ (above ok (h.mem_diffSet.1 hx).1 hk (h.mem_diffSet.1 hx).2) _ (bound hx).1)
  obtain ⟨z,hz⟩ := L.nonempty hH
  have ie : r η μ := (constant z hz).2 ▸ (bound (constant z hz).1).1
  obtain ⟨x,hx,gt⟩ := L.unbounded ok hH _ (h.value_mem ff ie)
  have lt := (bound (constant x hx).1).2
  rw [(constant x hx).2] at lt
  exact h.mem_irrefl _ ((Model.ordinal_mem ok (L.below hH _ hx)).1 _ gt _ lt)

theorem initial (ok : OrdinalIn r κ) (ne : ∃ x, r x κ) {μ : M} (hk : r μ κ) : ¬CardLE h κ μ := by
  rintro ⟨f,inj⟩
  obtain ⟨g,cg,mem,left⟩ := ModelOps.left_inverse h ((h.classMap_const f).apply h h.classMap_id) ne inj.inj
  obtain ⟨_,t,ft,ev,_⟩ := cg.onSet h μ
  apply L.regular ok μ hk t (h.IsFunction_of_values ft (fun x hx => ev x hx ▸ mem x))
  intro ξ hξ
  obtain ⟨x,hx,gt⟩ := L.unbounded ok L.univ ξ hξ
  have hi := h.value_mem inj.func hx
  have eqn : h.value t (h.value f x) = x := (ev _ hi).trans (left _ hx)
  exact ⟨_,hi,by rwa [eqn]⟩

theorem stationary (ok : OrdinalIn r κ) (hz : r h.emptySet κ) {S : M} (hs : r S F) : Stationary h κ S := by
  classical
  intro D cd
  by_contra disj
  let T := h.diffSet S (h.successor h.emptySet)
  have ht : r T F := L.tail hs _ hz
  let P (x η : M) := r η x ∧ ∀ d, r d D → r d x → ¬r η d
  let C := {p | P (h.first p) (h.second p)}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.membership h h.classMap_first)
    (h.all_mem_class (h.classMap_const D) (h.implication_class
      (h.classMap_second.membership h (h.classMap_first.comp h h.classMap_first))
      (h.class_neg ((h.classMap_first.comp h h.classMap_second).membership h h.classMap_second))))
  obtain ⟨g,cg,choose⟩ := h.choiceMap cc
  have rel (x η : M) : Rel r C x η ↔ P x η := by simp [C,h.rel_iff]
  have bound {x : M} (hx : r x T) : P x (g x) := by
    apply (rel x _).1 (choose x ?_)
    have ex : ∃ η, P x η := by
      by_contra! hn
      have xs := (h.mem_diffSet.1 hx).1
      apply disj
      refine ⟨x,xs,cd.closed x (L.below hs _ xs) (fun e => (h.mem_diffSet.1 hx).2 ((h.mem_successor _ _).2 (Or.inl e))) ?_⟩
      intro η he
      by_contra! no
      exact hn η ⟨he,fun d hd dx ed => no d hd ed dx⟩
    obtain ⟨η,he⟩ := ex
    exact ⟨η,(rel x η).2 he⟩
  obtain ⟨η,hη,H,hH,agree⟩ := L.regressive ok ht cg (fun _ hx => (bound hx).1)
  obtain ⟨d,hd,gt⟩ := cd.unbounded η hη
  obtain ⟨x,hx,dx⟩ := L.unbounded ok hH d (cd.below d hd)
  exact (bound (agree x hx).1).2 d hd dx ((agree x hx).2 ▸ gt)

theorem completelyIneffable (N : NaturalNumbers h) (ok : OrdinalIn r κ) (inf : r N.set κ) {S : M} (hs : r S F) :
    CompletelyIneffable N κ S := by
  have hz := ok.1 _ inf _ N.zero
  have one : h.upair h.emptySet h.emptySet = h.successor h.emptySet :=
    h.extensional _ _ (fun x => by simp only [h.mem_upair,h.mem_successor,h.not_mem_empty,or_self_iff,or_false])
  refine ⟨ok,inf,fun _ hk => L.initial ok ⟨_,hz⟩ hk,L.regular ok,F,
    ⟨L.below,L.upward,fun _ hT => L.stationary ok hz hT,?_,L.lists⟩,hs⟩
  intro T ht
  rw [one]
  exact L.tail ht _ hz

end ListFamily
end
end Cotorsion.GBC.MaterialIneffable
