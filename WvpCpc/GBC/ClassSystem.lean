import WvpCpc.GBC.Salce

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

/-- An inverse system of right modules indexed by the ordinals of a GBC model. -/
structure OrdinalSystem (R : RingFields M) where
  obj : M → Fields M
  arrow : M → M
  obj_class : ∀ i, h.ClassMap (fun a => obj a i)
  arrow_class : h.ClassMap arrow
  module : ∀ a, OrdinalIn r a → RightModule h R (obj a)
  linear : ∀ i j, OrdinalIn r j → (r i j ∨ i = j) → Linear h (R 0) (obj j) (obj i) (arrow (h.opair i j))
  identity : ∀ i, OrdinalIn r i → arrow (h.opair i i) = h.identity (obj i 0)
  comp : ∀ i j k, OrdinalIn r k → (r j k ∨ j = k) → (r i j ∨ i = j) → ∀ x, r x (obj k 0) →
    h.value (arrow (h.opair i j)) (h.value (arrow (h.opair j k)) x) = h.value (arrow (h.opair i k)) x

namespace OrdinalSystem
variable {h} {R : RingFields M} (T : OrdinalSystem h R)
noncomputable section

def map (i j : M) := T.arrow (h.opair i j)
theorem map_class {i j : M → M} (ci : h.ClassMap i) (cj : h.ClassMap j) : h.ClassMap (fun p => T.map (i p) (j p)) := (ci.pair h cj).comp h T.arrow_class

def Compatible (lam s : M) := (∀ i, r i lam → r (h.value s i) (T.obj i 0)) ∧
  ∀ j, r j lam → ∀ i, r i j → h.value (T.map i j) (h.value s j) = h.value s i

/-- The canonical map onto the internal inverse limit is bijective at every nonzero limit ordinal. -/
def Continuous := ∀ lam, OrdinalIn r lam → lam ≠ h.emptySet → h.successor (h.unionSet lam) ≠ lam →
  ∀ B s, IsFunction r lam B s → T.Compatible lam s →
    ∃! z, r z (T.obj lam 0) ∧ ∀ i, r i lam → h.value (T.map i lam) z = h.value s i

theorem Continuous.joint {T : OrdinalSystem h R} (ct : T.Continuous) {lam : M} (o : OrdinalIn r lam)
    (ne : lam ≠ h.emptySet) (lim : h.successor (h.unionSet lam) ≠ lam) {x y : M} (hx : r x (T.obj lam 0)) (hy : r y (T.obj lam 0))
    (agree : ∀ i, r i lam → h.value (T.map i lam) x = h.value (T.map i lam) y) : x = y := by
  let g := (T.map_class h.classMap_id (h.classMap_const lam)).apply h (h.classMap_const x)
  obtain ⟨B,s,fs,ev,_⟩ := g.onSet h lam
  have leg (i : M) (hi : r i lam) : h.value s i = h.value (T.map i lam) x := ev i hi
  have coh : T.Compatible lam s := by
    refine ⟨fun i hi => leg i hi ▸ h.value_mem (T.linear _ _ o (Or.inl hi)).func hx,?_⟩
    intro j hj i ij
    rw [leg j hj,leg i (o.1 _ hj _ ij)]
    exact T.comp i j lam o (Or.inl hj) (Or.inl ij) x hx
  exact (ct lam o ne lim B s fs coh).unique ⟨hx,fun i hi => (leg i hi).symm⟩
    ⟨hy,fun i hi => (agree i hi).symm.trans (leg i hi).symm⟩

end
end OrdinalSystem
end Cotorsion.GBC.InternalModule
