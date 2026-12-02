import WvpCpc.GBC.StageChoices

namespace Cotorsion.GBC.InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {C : Fin 2 → Set M} {R : RingFields M}
noncomputable section
open scoped Classical

namespace Choices
variable (c : Choices h C R)

def prior (h : Model r classes) (s : M) := h.unionSet (h.domain s)
def previousNode (h : Model r classes) (s : M) := h.value s (prior h s)
def previousObject (h : Model r classes) (s : M) := h.first (previousNode h s)
def previousRow (h : Model r classes) (s : M) := h.second (previousNode h s)

private theorem prior_class : h.ClassMap (prior h) := h.classMap_domain.comp h h.classMap_unionSet
private theorem previousNode_class : h.ClassMap (previousNode h) := Model.ClassMap.apply h h.classMap_id prior_class
private theorem previousObject_class : h.ClassMap (previousObject h) := previousNode_class.comp h h.classMap_first
private theorem previousRow_class : h.ClassMap (previousRow h) := previousNode_class.comp h h.classMap_second

def nextObject (s : M) := if previousObject h s ∈ C 0 then previousObject h s else h.first (h.second (c.extension (previousObject h s)))
def nextArrow (s : M) := if previousObject h s ∈ C 0 then h.identity (h.first (h.first (previousObject h s))) else
  h.second (h.second (h.second (c.extension (previousObject h s))))

private theorem nextObject_class (hc : C 0 ∈ classes) : h.ClassMap c.nextObject := by
  have L := previousObject_class.comp h c.extension_class
  exact Model.ClassMap.ite h (previousObject_class.preimage h hc) previousObject_class
    ((L.comp h h.classMap_second).comp h h.classMap_first)

private theorem nextArrow_class (hc : C 0 ∈ classes) : h.ClassMap c.nextArrow := by
  have L := previousObject_class.comp h c.extension_class
  exact Model.ClassMap.ite h (previousObject_class.preimage h hc)
    (((previousObject_class.comp h h.classMap_first).comp h h.classMap_first).comp h h.classMap_identity)
    (((L.comp h h.classMap_second).comp h h.classMap_second).comp h h.classMap_second)

private def earlierArrow (z : M) :=
  let s := h.first z
  let i := h.second z
  if i = prior h s then c.nextArrow s else h.compose (c.nextArrow s) (h.value (previousRow h s) i)

private theorem earlierArrow_class (hc : C 0 ∈ classes) : h.ClassMap c.earlierArrow := by
  have p := h.classMap_first.comp h (nextArrow_class c hc)
  have q := Model.ClassMap.apply h (h.classMap_first.comp h previousRow_class) h.classMap_second
  exact Model.ClassMap.ite h (h.classMap_second.equalizer h (h.classMap_first.comp h prior_class)) p (h.classMap_compose p q)

/-- The successor row extends the adjoining epimorphism by composition with the earlier maps. -/
def successorNode (hc : C 0 ∈ classes) (s : M) :=
  h.opair (c.nextObject s) (h.table c.earlierArrow (earlierArrow_class c hc) s (h.domain s))

private theorem successorNode_class (hc : C 0 ∈ classes) : h.ClassMap (c.successorNode hc) :=
  (nextObject_class c hc).pair h (Model.ClassMap.table h (earlierArrow_class c hc) h.classMap_domain)

def step (hc : C 0 ∈ classes) (X : Fields M) (s : M) :=
  if h.domain s = h.emptySet then node h X h.emptySet else
    if h.successor (prior h s) = h.domain s then c.successorNode hc s else c.limit ((ofHistory h s).code h)

theorem step_class (hc : C 0 ∈ classes) (X : Fields M) : h.ClassMap (c.step hc X) :=
  Model.ClassMap.ite h (h.classMap_domain.equalizer h (h.classMap_const h.emptySet)) (h.classMap_const _) <|
    Model.ClassMap.ite h ((prior_class.comp h h.classMap_successor).equalizer h h.classMap_domain) (successorNode_class c hc)
      ((classMap_ofHistory h).comp h c.limit_class)

theorem successor_value (hc : C 0 ∈ classes) (s : M) :
    h.first (c.successorNode hc s) = c.nextObject s ∧ ∀ i, r i (h.domain s) →
      h.value (h.second (c.successorNode hc s)) i =
        if i = prior h s then c.nextArrow s else h.compose (c.nextArrow s) (h.value (previousRow h s) i) := by
  refine ⟨h.first_pair _ _,fun i hi => ?_⟩
  simp [successorNode,h.table_val _ _ _ _ hi,earlierArrow]

theorem next_of_outside {s : M} {X : Fields M} (e : previousObject h s = InternalModule.code h X)
    (hX : IsModule h C R X) (outside : InternalModule.code h X ∉ C 0) :
    ∃ K Y : Fields M, ∃ j, c.nextObject s = InternalModule.code h Y ∧
      IsModule h C R K ∧ IsModule h C R Y ∧ InternalModule.code h K ∈ C 1 ∧
      ShortExact h C R K Y X j (c.nextArrow s) ∧ ¬ HasSection h C R Y X (c.nextArrow s) := by
  obtain ⟨K,Y,j,p,ee,hK,hY,inB,seq,ns⟩ := c.extension_spec X hX outside
  refine ⟨K,Y,j,?_⟩
  simpa [nextObject,nextArrow,e,outside,ee,extensionCode] using And.intro (rfl : InternalModule.code h Y = InternalModule.code h Y) ⟨hK,hY,inB,seq,ns⟩

theorem next_of_inside {s : M} {X : Fields M} (e : previousObject h s = InternalModule.code h X)
    (inside : InternalModule.code h X ∈ C 0) :
    c.nextObject s = InternalModule.code h X ∧ c.nextArrow s = h.identity (X 0) := by
  simp only [nextObject,nextArrow,e,if_pos inside,true_and]
  simp [InternalModule.code]

theorem limit_of_history {s : M}
    (H : ∀ i, r i (h.domain s) → RightModule h R (object h s i))
    (P : ∀ i, r i (h.domain s) → ∀ j, r j (h.domain s) → r i j → Linear h (R 0) (object h s j) (object h s i) (leg h s i j)) :
    ∃ Y π, c.limit ((ofHistory h s).code h) = node h Y π ∧ (ofHistory h s).IsLimit h C R Y π :=
  c.limit_spec _ (ofHistory_wellFormed h H P)

end Choices

/-- The class recursion in Corollary 1.2 on set-coded histories, with the choices at successor and limit ordinals. -/
theorem ordinalTower (C : Fin 2 → Set M) (R : RingFields M) (hc : ∀ i, C i ∈ classes)
    (ring : RingAxioms h R) (pair : evaluate h C AlgebraFormula.pair (ringList R) (R 0)) (X : Fields M) :
    ∃ (c : Choices h C R) (G : Set M), G ∈ classes ∧
      (∀ p ∈ G, ∃ a y, OrdinalIn r a ∧ OrderedPair r a y p) ∧
      ∀ a, OrdinalIn r a → (∃! y, Rel r G a y) ∧ ∃ s,
        (∀ p, r p s ↔ p ∈ G ∧ InDomain r a p) ∧ ∀ y, Rel r G a y ↔ y = c.step (hc 0) X s := by
  obtain ⟨c⟩ := choices_nonempty h C R hc ring pair
  exact ⟨c,(c.step_class (hc 0) X).recursion h⟩

end
end Cotorsion.GBC.InternalModule.Diagram
