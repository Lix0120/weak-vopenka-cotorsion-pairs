import WvpCpc.GBC.RelationalLanguage
import WvpCpc.GBC.WordInduction

namespace Cotorsion.GBC
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A nonempty set forcing with its order relation in the model. -/
structure ForcingOrder (h : Model r classes) where
  carrier : M
  order : M
  typed : SubsetOf r order (h.product carrier carrier)
  nonempty : ∃ p, r p carrier
  refl : ∀ p, r p carrier → r (h.opair p p) order
  trans : ∀ p, r p carrier → ∀ q, r q carrier → ∀ u, r u carrier →
    r (h.opair p q) order → r (h.opair q u) order → r (h.opair p u) order
  antisymm : ∀ p, r p carrier → ∀ q, r q carrier → r (h.opair p q) order → r (h.opair q p) order → p=q

abbrev ForcingOrder.Le (P : ForcingOrder h) (q p : M) := r (h.opair q p) P.order

namespace RelationalLanguage
variable {N : NaturalNumbers h} (L : RelationalLanguage N)
abbrev Decides (d p x y : M) := r (h.opair (h.opair p x) y) d

/-- A forcing name for a homomorphism of ground structures, by its decision relation. -/
structure HomName (P : ForcingOrder h) (X Y d : M) : Prop where
  typed : SubsetOf r d (h.product (h.product P.carrier (h.first X)) (h.first Y))
  mono : ∀ p, r p P.carrier → ∀ q, r q P.carrier → P.Le q p → ∀ x y, Decides (h := h) d p x y → Decides (h := h) d q x y
  dense : ∀ p, r p P.carrier → ∀ x, r x (h.first X) → ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ y, Decides (h := h) d q x y
  unique : ∀ p x y z, Decides (h := h) d p x y → Decides (h := h) d p x z → y=z
  preserve : ∀ p, r p P.carrier → ∀ s, r s L.symbols → ∀ t, r t (relation (h := h) X s) →
    ∀ u, IsFunction r (h.value L.arity s) (h.first Y) u →
      (∀ i, r i (h.value L.arity s) → Decides (h := h) d p (h.value t i) (h.value u i)) → r u (relation (h := h) Y s)

namespace HomName
variable {L} {P : ForcingOrder h} {X Y d : M}

theorem parts (n : L.HomName P X Y d) {p x y : M} (e : Decides (h := h) d p x y) :
    (r p P.carrier ∧ r x (h.first X)) ∧ r y (h.first Y) := by
  obtain ⟨px,my⟩ := h.pair_mem_product.1 (n.typed _ e)
  exact ⟨h.pair_mem_product.1 px,my⟩

/-- A class of decisions restricts to a material name. -/
theorem decisions_set (P : ForcingOrder h) (X Y : M) {A : M → M → M → Prop}
    (ca : {t | A (h.first (h.first t)) (h.second (h.first t)) (h.second t)} ∈ classes) :
    ∃ d, SubsetOf r d (h.product (h.product P.carrier (h.first X)) (h.first Y)) ∧
      ∀ p x y, Decides (h := h) d p x y ↔ (r p P.carrier ∧ r x (h.first X)) ∧ r y (h.first Y) ∧ A p x y := by
  obtain ⟨d,mem⟩ := h.separation _ ca (h.product (h.product P.carrier (h.first X)) (h.first Y))
  refine ⟨d,fun _ m => ((mem _).1 m).1,fun p x y => ?_⟩
  simp only [Decides,mem,h.pair_mem_product,Set.mem_setOf_eq,h.first_pair,h.second_pair,and_assoc]

theorem check (P : ForcingOrder h) {f : M} (sx : L.Structure X) (F : L.Hom X Y f) :
    ∃ d, L.HomName P X Y d ∧ ∀ p, r p P.carrier → ∀ x, r x (h.first X) → ∀ y, Decides (h := h) d p x y ↔ h.value f x=y := by
  let A (_p x y : M) := h.value f x=y
  have ca : {t | A (h.first (h.first t)) (h.second (h.first t)) (h.second t)} ∈ classes :=
    ((h.classMap_const f).apply h (h.classMap_first.comp h h.classMap_second)).equalizer h h.classMap_second
  obtain ⟨d,typed,mem⟩ := decisions_set P X Y ca
  have iff (p x y : M) (mp : r p P.carrier) (mx : r x (h.first X)) :
      Decides (h := h) d p x y ↔ h.value f x=y :=
    ⟨fun v => ((mem _ _ _).1 v).2.2,fun e => (mem _ _ _).2 ⟨⟨mp,mx⟩,e ▸ h.value_mem F.func mx,e⟩⟩
  refine ⟨d,⟨typed,?_,?_,?_,?_⟩,fun p mp x mx y => iff p x y mp mx⟩
  · intro p _ q mq _ x y v
    obtain ⟨⟨_,mx⟩,my,e⟩ := (mem _ _ _).1 v
    exact (mem _ _ _).2 ⟨⟨mq,mx⟩,my,e⟩
  · intro p mp x mx
    exact ⟨p,mp,P.refl p mp,_,(iff _ _ _ mp mx).2 rfl⟩
  · intro p x y z e e'
    exact ((mem _ _ _).1 e).2.2.symm.trans ((mem _ _ _).1 e').2.2
  · intro p _ s ms t mt u fu eq
    have ft := sx.tuples _ ms _ mt
    have same := h.function_ext (h.compose_function ft F.func) fu (fun i mi =>
      (h.compose_value ft mi).trans (((mem _ _ _).1 (eq i mi)).2.2))
    exact same ▸ F.preserve s ms t mt

end HomName
end RelationalLanguage
end
end Cotorsion.GBC
