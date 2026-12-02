import WvpCpc.GBC.RelationalHomName
import WvpCpc.GBC.CofinalSections
import WvpCpc.GBC.GameHull

namespace Cotorsion.GBC.Ineffable
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

structure SetDecisions (P : ForcingOrder h) (A B : M) where
  sets : M → M → M → Prop
  sets_class : ∀ {p X x : M → M}, h.ClassMap p → h.ClassMap X → h.ClassMap x → {t | sets (p t) (X t) (x t)} ∈ classes
  set_mem : ∀ {p X x}, r p P.carrier → SubsetOf r X A → sets p X x → SubsetOf r x B
  sets_mono : ∀ {p q X x}, r p P.carrier → r q P.carrier → P.Le q p → sets p X x → sets q X x
  sets_dense : ∀ {p X}, r p P.carrier → SubsetOf r X A → ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ x, sets q X x
  sets_unique : ∀ {p X x y}, r p P.carrier → SubsetOf r X A → sets p X x → sets p X y → x=y
  empty : ∀ {p}, r p P.carrier → sets p h.emptySet h.emptySet
  cap : ∀ {p X Y x y}, r p P.carrier → SubsetOf r X A → SubsetOf r Y A → sets p X x → sets p Y y →
    sets p (h.interSet X Y) (h.interSet x y)
  compl : ∀ {p X x}, r p P.carrier → SubsetOf r X A → sets p X x → sets p (h.diffSet A X) (h.diffSet B x)

namespace SetDecisions
variable {P : ForcingOrder h} {A B : M} (d : SetDecisions P A B)

def Bad (ξ : M) := ∃ q, r q P.carrier ∧ ∃ v, d.sets q (h.upair ξ ξ) v ∧ ¬r ξ v

theorem bad_class : {ξ | d.Bad ξ} ∈ classes := by
  apply h.exists_class
  refine h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.exists_class ?_)
  have cx := h.classMap_first.comp h h.classMap_first
  exact h.class_conj (d.sets_class (h.classMap_first.comp h h.classMap_second) (NaturalNumbers.singleton_class cx) h.classMap_second)
    (h.class_neg (cx.membership h h.classMap_second))

theorem singleton_subset {ξ : M} (m : r ξ A) : SubsetOf r (h.upair ξ ξ) A :=
  fun x mx => (or_self_iff.1 (h.mem_upair.1 mx) : x=ξ).symm ▸ m

theorem mem_iff_of_good {p X x ξ : M} (mp : r p P.carrier) (mX : SubsetOf r X A) (v : d.sets p X x)
    (mξ : r ξ A) (good : ¬d.Bad ξ) : r ξ x ↔ r ξ X := by
  classical
  have sub := singleton_subset (h:=h) mξ
  obtain ⟨q,mq,qp,y,vy⟩ := d.sets_dense mp sub
  have my : r ξ y := by by_contra neg; exact good ⟨q,mq,y,vy,neg⟩
  have c := d.cap mq mX sub (d.sets_mono mp mq qp v) vy
  by_cases m : r ξ X
  · have eq : h.interSet X (h.upair ξ ξ) = h.upair ξ ξ := h.extensional _ _ (fun a => by
      rw [h.mem_interSet]
      exact ⟨And.right,fun ma => ⟨(or_self_iff.1 (h.mem_upair.1 ma) : a=ξ).symm ▸ m,ma⟩⟩)
    rw [eq] at c
    have same := d.sets_unique mq sub c vy
    exact iff_of_true (h.mem_interSet.1 (same.symm ▸ my)).1 m
  · have eq : h.interSet X (h.upair ξ ξ) = h.emptySet := h.extensional _ _ (fun a => by
      rw [h.mem_interSet]
      exact ⟨fun ⟨ma,ms⟩ => (m ((or_self_iff.1 (h.mem_upair.1 ms) : a=ξ) ▸ ma)).elim,fun ma => (h.not_mem_empty _ ma).elim⟩)
    rw [eq] at c
    have same := d.sets_unique mq (fun _ e => (h.not_mem_empty _ e).elim) c (d.empty mq)
    exact iff_of_false (fun mx => h.not_mem_empty _ (same ▸ h.mem_interSet.2 ⟨mx,my⟩)) m

structure Critical (κ : M) where
  condition : M
  condition_mem : r condition P.carrier
  ordinal : OrdinalIn r κ
  source : SubsetOf r B A
  target : OrdinalIn r B
  member : r κ B
  fixed : ∀ ξ, r ξ κ → ¬ d.Bad ξ
  value : M
  atom : d.sets condition (h.upair κ κ) value
  omitted : ¬r κ value

namespace Critical
variable {d} {κ : M} (c : d.Critical κ)
include c

theorem below : SubsetOf r κ A := fun _ m => c.source _ (c.target.1 _ c.member _ m)

theorem restrict_at {p X x : M} (mp : r p P.carrier) (sX : SubsetOf r X A) (v : d.sets p X x) :
    h.interSet x κ=h.interSet X κ := by
  apply h.extensional
  intro ξ
  simp only [h.mem_interSet]
  exact ⟨fun ⟨a,b⟩ => ⟨(d.mem_iff_of_good mp sX v (c.below _ b) (c.fixed _ b)).1 a,b⟩,
    fun ⟨a,b⟩ => ⟨(d.mem_iff_of_good mp sX v (c.below _ b) (c.fixed _ b)).2 a,b⟩⟩

def Positive (S : M) := ∃ q, r q P.carrier ∧ P.Le q c.condition ∧ ∃ s, d.sets q S s ∧ r κ s

theorem positive_class : {S | c.Positive S} ∈ classes := by
  apply h.exists_class
  refine h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
    ((h.classMap_second.pair h (h.classMap_const _)).membership h (h.classMap_const _)) (h.exists_class ?_))
  exact h.class_conj (d.sets_class (h.classMap_first.comp h h.classMap_second) (h.classMap_first.comp h h.classMap_first) h.classMap_second)
    ((h.classMap_const κ).membership h h.classMap_second)

def family := (h.separation _ c.positive_class (h.powerSet κ)).choose

theorem mem_family {S : M} : r S c.family ↔ SubsetOf r S κ ∧ c.Positive S := by
  rw [family,(h.separation _ c.positive_class (h.powerSet κ)).choose_spec,h.mem_powerSet]; rfl

theorem empty_not_mem : ¬r h.emptySet c.family := by
  rintro m
  obtain ⟨q,mq,_,s,v,ms⟩ := (c.mem_family.1 m).2
  have eq := d.sets_unique mq (fun _ a => (h.not_mem_empty _ a).elim) v (d.empty mq)
  exact h.not_mem_empty κ (eq ▸ ms)

theorem upward {S T : M} (mS : r S c.family) (st : SubsetOf r S T) (tk : SubsetOf r T κ) : r T c.family := by
  obtain ⟨sk,q,mq,qp,s,vs,ms⟩ := c.mem_family.1 mS
  have sA : SubsetOf r S A := fun _ m => c.below _ (sk _ m)
  have tA : SubsetOf r T A := fun _ m => c.below _ (tk _ m)
  obtain ⟨a,ma,aq,t,vt⟩ := d.sets_dense mq tA
  have eq : h.interSet S T=S := h.extensional _ _ (fun x => h.mem_interSet.trans ⟨And.left,fun m => ⟨m,st x m⟩⟩)
  have v := d.cap ma sA tA (d.sets_mono mq ma aq vs) vt
  rw [eq] at v
  have same := d.sets_unique ma sA (d.sets_mono mq ma aq vs) v
  exact c.mem_family.2 ⟨tk,a,ma,P.trans _ ma _ mq _ c.condition_mem aq qp,t,vt,(h.mem_interSet.1 (same ▸ ms)).2⟩

end Critical
end SetDecisions
end
end Cotorsion.GBC.Ineffable
