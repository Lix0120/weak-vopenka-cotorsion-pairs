import WvpCpc.GBC.PresheafAction
import WvpCpc.GBC.TwoElementCategoryAlgebra

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

def pointed (F : Presheaf h) (I S : M) : PointedRightAction (injectiveMonoid h I S) where
  carrier := F.carrier S
  basis := F.basis S
  zero := h.emptySet
  act := F.act
  act_class := F.act_class
  nonzero _ := F.nonzero
  zero_mem := F.mem_carrier.2 (Or.inl rfl)
  closed := F.act_mem
  zero_act x _ := F.zero_act x
  act_zero a _ := F.act_zero a
  one_act x _ := F.act_one x
  mul_act := F.mul_act

/-- The right modules k, Mᵦ and Eₐ of §2 are the linearizations of the constant presheaf,
the presheaf of injections into Hᵦ and the presheaf Fₐ. -/
def linearization (N : NaturalNumbers h) (F : Presheaf h) (I S : M) :=
  ((F.pointed I S).exists_extension (TwoElementRing.coefficients N)).some

theorem rightModule (N : NaturalNumbers h) (F : Presheaf h) (I S : M) :
    RightModule h (twoElementAlgebra N I S).fields (linearization N F I S).fields :=
  (linearization N F I S).module _

structure Hom (F G : Presheaf h) where
  map : M → M → M
  internal : h.ClassMap (fun p => map (h.first p) (h.second p))
  mem : ∀ C, IsGraph r C → ∀ z, r z (F.obj C) → r (map C z) (G.obj C)
  naturality : ∀ C D a z, IsGraph r C → IsGraph r D → r a (graphInjections h C D) → r z (F.obj D) →
    map C (F.pull a z) = G.pull a (map D z)

def augmentation (F : Presheaf h) : Hom F (terminal h) where
  map _ _ := h.emptySet
  internal := h.classMap_const _
  mem _ _ _ _ := h.mem_upair.2 (Or.inl rfl)
  naturality _ _ _ _ _ _ _ _ := rfl

def inclusion (T : ReverseGraphSystem h) (X : M) {i : M} (oi : OrdinalIn r i) :
    Hom (injections (T.obj i) (T.graph i oi)) (stage T X oi) where
  map _ z := h.opair h.emptySet z
  internal := (h.classMap_const _).pair h h.classMap_second
  mem _ _ z hz := T.mem_presheaf.2 (Or.inl ⟨z,((mem_graphInjections h).1 hz).1,rfl⟩)
  naturality _ _ _ _ _ _ _ _ := by simp [stage,injections,ReverseGraphSystem.restrictElement]

variable {F G : Presheaf h} (f : Hom F G)

def Hom.onGenerator (x : M) := if x = h.emptySet then h.emptySet else h.opair (h.first x) (f.map (h.first x) (h.second x))

private theorem pair_ne_zero (C z : M) : h.opair C z ≠ h.emptySet := by
  intro e
  apply h.not_mem_empty (h.upair C C)
  rw [← e]
  exact h.mem_upair.2 (Or.inl rfl)

theorem Hom.on_pair (C z : M) : f.onGenerator (h.opair C z) = h.opair C (f.map C z) := by
  simp [Hom.onGenerator,pair_ne_zero]

theorem Hom.on_zero : f.onGenerator h.emptySet = h.emptySet := by simp [Hom.onGenerator]

theorem Hom.generator_class : h.ClassMap f.onGenerator :=
  Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const _)) (h.classMap_const _)
    (h.classMap_first.pair h f.internal)

theorem Hom.generator_mem {I S : M} (sub : SubsetOf r S (objects h I)) {x : M} (m : r x (F.carrier S)) :
    r (f.onGenerator x) (G.carrier S) := by
  rcases F.mem_carrier.1 m with rfl | m
  · exact f.on_zero.symm ▸ G.mem_carrier.2 (Or.inl rfl)
  obtain ⟨C,hC,z,hz,rfl⟩ := F.mem_basis.1 m
  rw [f.on_pair]
  exact G.mem_carrier.2 (Or.inr (G.mem_basis.2 ⟨C,hC,_,f.mem C ((mem_objects h).1 (sub _ hC)).2 z hz,rfl⟩))

theorem Hom.equivariant {I S a x : M} (ha : r a (injectiveCarrier h I S)) (hx : r x (F.carrier S)) :
    f.onGenerator (F.act a x) = G.act a (f.onGenerator x) := by
  rcases F.mem_carrier.1 hx with rfl | hx'
  · simp only [act_zero,f.on_zero]
  rcases (mem_injectiveCarrier h).1 ha with rfl | ha'
  · simp only [zero_act,f.on_zero]
  rcases (mem_injectiveBasis h).1 ha' with rfl | ⟨a,am,rfl⟩
  · simp only [act_one]
  obtain ⟨C,_,z,hz,rfl⟩ := F.mem_basis.1 hx'
  obtain ⟨m,_,_,inj⟩ := (mem_injectiveArrows h).1 am
  obtain ⟨U,hU,V,hV,g,_,rfl⟩ := (mem_arrows h).1 m
  simp only [source_tag,target_tag,arrow_tag] at inj
  by_cases e : V = C
  · subst C
    simp only [f.on_pair,act_arrow,source_tag,target_tag,arrow_tag,ite_true]
    exact congrArg (h.opair U) (f.naturality U V g z ((mem_objects h).1 hU).2 ((mem_objects h).1 hV).2 inj hz)
  · simp only [f.on_pair,act_arrow,source_tag,target_tag,e,ite_false,f.on_zero]

/-- The module map on generators δ_z ↦ δ_{f(z)}; augmentation gives uᵦ and εₐ
and the inclusion of the first summand gives ιᵦ. -/
theorem Hom.linear (N : NaturalNumbers h) {I S : M} (sub : SubsetOf r S (objects h I)) :
    ∃ g, Linear h ((twoElementAlgebra N I S).fields 0) (linearization N F I S).fields (linearization N G I S).fields g ∧
      ∀ x, (hx : r x (F.carrier S)) →
        h.value g ((F.pointed I S).vector (TwoElementRing.coefficients N) x hx).1 =
          ((G.pointed I S).vector (TwoElementRing.coefficients N) (f.onGenerator x) (f.generator_mem sub hx)).1 := by
  obtain ⟨_,p,cp,ev,_⟩ := f.generator_class.onSet h (F.carrier S)
  have cf := h.IsFunction_of_values cp (fun x hx => (ev x hx).symm ▸ f.generator_mem sub hx)
  have m := PointedRightAction.induced_map (TwoElementRing.coefficients N)
    (linearization N F I S) (linearization N G I S) (twoElementAlgebra N I S) cf
    ((ev _ (F.mem_carrier.2 (Or.inl rfl))).trans f.on_zero) (fun s hs x hx => by
      change h.value p (F.act s x) = G.act s (h.value p x)
      rw [ev _ (F.act_mem hs hx),ev _ hx,f.equivariant hs hx])
  obtain ⟨g,lin,val⟩ := m
  refine ⟨g,lin,fun x hx => (val x hx).trans ?_⟩
  exact congrArg ((G.pointed I S).elem (TwoElementRing.coefficients N)) (ev x hx)

end
end Cotorsion.GBC.BoundedGraph.Presheaf
