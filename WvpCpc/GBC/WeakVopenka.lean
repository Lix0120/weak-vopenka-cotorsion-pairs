import WvpCpc.GBC.Graphs
import WvpCpc.GBC.Ordinals

namespace Cotorsion.GBC
open CategoryTheory Opposite Wilson
universe u
variable {M : Type*}

def GraphOn (r : M → M → Prop) (v e : M) : Prop :=
  ∀ p, r p e → ∃ x y, r x v ∧ r y v ∧ OrderedPair r x y p

def IsGraph (r : M → M → Prop) (g : M) : Prop :=
  ∃ v e, OrderedPair r v e g ∧ GraphOn r v e

def IsFunction (r : M → M → Prop) (x y f : M) : Prop :=
  (∀ p, r p f → ∃ a b, r a x ∧ r b y ∧ OrderedPair r a b p) ∧
  ∀ a, r a x → ∃! b, GraphEntry r f a b

def IsGraphHom (r : M → M → Prop) (g h f : M) : Prop :=
  ∃ v e w d, OrderedPair r v e g ∧ OrderedPair r w d h ∧ IsFunction r v w f ∧
    ∀ a b c t, GraphEntry r e a b → GraphEntry r f a c → GraphEntry r f b t → GraphEntry r d c t

/-- A class of graphs indexed by Ord with exactly one homomorphism Gβ → Gα for α ≤ β and none otherwise. -/
def IsReverseOrdinalDiagram (r : M → M → Prop) (D : Set M) : Prop :=
  (∀ z ∈ D, ∃ a g, OrdinalIn r a ∧ IsGraph r g ∧ OrderedPair r a g z) ∧
  (∀ a, OrdinalIn r a → ∃! g, Rel r D a g) ∧
  ∀ a b g h, Rel r D a g → Rel r D b h →
    ((r a b ∨ a = b) ↔ ∃ f, IsGraphHom r h g f) ∧
    ∀ f t, IsGraphHom r h g f → IsGraphHom r h g t → f = t

/-- Weak Vopěnka's principle for the given two-sorted structure. -/
def ModelWVP (r : M → M → Prop) (classes : Set (Set M)) : Prop :=
  ¬ ∃ D ∈ classes, IsReverseOrdinalDiagram r D

@[simp] theorem graphOn_material (v e : ZFSet.{u}) : GraphOn MaterialMem v e ↔ e ⊆ v.prod v := by
  constructor
  · intro h p hp
    obtain ⟨x,y,hx,hy,hp⟩ := h p hp
    exact ZFSet.mem_prod.2 ⟨x,hx,y,hy,(orderedPair_material _ _ _).1 hp⟩
  · intro h p hp
    obtain ⟨x,hx,y,hy,he⟩ := ZFSet.mem_prod.1 (h hp)
    exact ⟨x,y,hx,hy,(orderedPair_material _ _ _).2 he⟩

@[simp] theorem isGraph_material (g : ZFSet.{u}) : IsGraph MaterialMem g ↔ ∃ G : GraphCode.{u}, G.code = g := by
  simp only [IsGraph,orderedPair_material,graphOn_material]
  exact ⟨fun ⟨v,e,h,w⟩ => ⟨⟨v,e,w⟩,h.symm⟩,fun ⟨G,h⟩ => ⟨_,_,h.symm,G.isRelation⟩⟩

@[simp] theorem graphEntry_material (f x y : ZFSet.{u}) : GraphEntry MaterialMem f x y ↔ ZFSet.pair x y ∈ f := by
  simp [GraphEntry]

@[simp] theorem isFunction_material (v w f : ZFSet.{u}) : IsFunction MaterialMem v w f ↔ ZFSet.IsFunc v w f := by
  simp only [IsFunction,graphEntry_material,orderedPair_material,ZFSet.IsFunc]
  apply and_congr_left
  intro _
  constructor
  · intro h p hp
    obtain ⟨a,b,ha,hb,e⟩ := h p hp
    exact ZFSet.mem_prod.2 ⟨a,ha,b,hb,e⟩
  · intro h p hp
    obtain ⟨a,ha,b,hb,e⟩ := ZFSet.mem_prod.1 (h hp)
    exact ⟨a,b,ha,hb,e⟩

@[simp] theorem isGraphHom_material (G H : GraphCode.{u}) (f : ZFSet.{u}) :
    IsGraphHom MaterialMem G.code H.code f ↔ f ∈ G.homSet H := by
  simp only [IsGraphHom,GraphCode.code,orderedPair_material,ZFSet.pair_inj,isFunction_material,
    graphEntry_material,GraphCode.mem_homSet,GraphCode.Preserves]
  constructor
  · rintro ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h,w⟩
    exact ⟨h,w⟩
  · exact fun ⟨h,w⟩ => ⟨_,_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,h,w⟩

namespace IsReverseOrdinalDiagram
variable {D : Set ZFSet.{u}} (h : IsReverseOrdinalDiagram MaterialMem D)
include h

private theorem exists_graph (α : Ordinal.{u}) : ∃ G : GraphCode.{u}, ZFSet.pair (ordinalSet α) G.code ∈ D := by
  obtain ⟨g,hg,_⟩ := h.2.1 (ordinalSet α) ((ordinalIn_material _).2 (isOrdinal_ordinalSet α))
  have H := (rel_material _ _ _).1 hg
  obtain ⟨a,b,_,hb,e⟩ := h.1 _ H
  obtain ⟨_,rfl⟩ := ZFSet.pair_inj.1 ((orderedPair_material _ _ _).1 e)
  obtain ⟨G,rfl⟩ := (isGraph_material _).1 hb
  exact ⟨G,H⟩

noncomputable def graph (α : Ordinal.{u}) := (h.exists_graph α).choose

theorem graph_mem (α : Ordinal.{u}) : ZFSet.pair (ordinalSet α) (h.graph α).code ∈ D :=
  (h.exists_graph α).choose_spec

private theorem graph_arrows (α β : Ordinal.{u}) :
    (α ≤ β ↔ Nonempty ((h.graph β).toGraph ⟶ (h.graph α).toGraph)) ∧
    Subsingleton ((h.graph β).toGraph ⟶ (h.graph α).toGraph) := by
  obtain ⟨hx,hu⟩ := h.2.2 _ _ _ _ ((rel_material _ _ _).2 (h.graph_mem α))
    ((rel_material _ _ _).2 (h.graph_mem β))
  let e := (h.graph β).toGraphPresentation.homEquiv (h.graph α).toGraphPresentation
  have ha : (MaterialMem (ordinalSet α) (ordinalSet β) ∨ ordinalSet α = ordinalSet β) ↔ α ≤ β := by
    rw [MaterialMem,ordinalSet_mem_iff,ordinalSet_injective.eq_iff,le_iff_lt_or_eq]
  refine ⟨⟨?_,?_⟩,⟨?_⟩⟩
  · intro hab
    obtain ⟨f,hf⟩ := hx.1 (ha.2 hab)
    exact ⟨e.symm ⟨f,(isGraphHom_material _ _ _).1 hf⟩⟩
  · rintro ⟨f⟩
    exact ha.1 (hx.2 ⟨(e f).val,(isGraphHom_material _ _ (e f).val).2 (e f).prop⟩)
  · intro f g
    apply e.injective
    exact Subtype.ext (hu (e f).val (e g).val ((isGraphHom_material _ _ (e f).val).2 (e f).prop) ((isGraphHom_material _ _ (e g).val).2 (e g).prop))

noncomputable def functor : Ordinal.{u}ᵒᵖ ⥤ DirectedGraph.{u} where
  obj α := (h.graph α.unop).toGraph
  map {α β} f := ((h.graph_arrows β.unop α.unop).1.1 (le_of_op_hom f)).some
  map_id α := (h.graph_arrows α.unop α.unop).2.elim _ _
  map_comp {α _ γ} _ _ := (h.graph_arrows γ.unop α.unop).2.elim _ _

instance : h.functor.Full where
  map_surjective {α β} f :=
    ⟨(homOfLE ((h.graph_arrows β.unop α.unop).1.2 ⟨f⟩)).op,(h.graph_arrows β.unop α.unop).2.elim _ _⟩

instance : h.functor.Faithful where map_injective _ := Subsingleton.elim _ _

end IsReverseOrdinalDiagram

/-- Universe-bounded WVP gives the material WVP statement for every class part. -/
theorem modelWVP_of_weakVopenka (classes : Set (Set ZFSet.{u})) (w : WeakVopenka.{u}) : ModelWVP MaterialMem classes :=
  fun ⟨_,_,h⟩ => w ⟨h.functor,inferInstance,inferInstance⟩

/-- In the full class model the material and categorical formulations of WVP agree. -/
theorem full_modelWVP_iff : ModelWVP MaterialMem (Set.univ : Set (Set ZFSet.{u})) ↔ WeakVopenka.{u} := by
  refine ⟨?_,modelWVP_of_weakVopenka _⟩
  rintro w ⟨F,hF,_⟩
  let G (α : Ordinal.{u}) := GraphCode.ofGraph (F.obj (op α))
  let D : Set ZFSet.{u} := {z | ∃ α : Ordinal.{u}, z = ZFSet.pair (ordinalSet α) (G α).code}
  have he (a g : ZFSet.{u}) : Rel MaterialMem D a g ↔ ∃ α, a = ordinalSet α ∧ g = (G α).code := by
    rw [rel_material]
    simp only [D,Set.mem_setOf_eq,ZFSet.pair_inj]
  apply w
  refine ⟨D,trivial,?_,?_,?_⟩
  · rintro z ⟨α,rfl⟩
    exact ⟨_,_,(ordinalIn_material _).2 (isOrdinal_ordinalSet α),(isGraph_material _).2 ⟨G α,rfl⟩,
      (orderedPair_material _ _ _).2 rfl⟩
  · intro a ha
    obtain ⟨α,rfl⟩ := isOrdinal_iff.1 ((ordinalIn_material _).1 ha)
    refine ⟨(G α).code,(he _ _).2 ⟨α,rfl,rfl⟩,?_⟩
    intro g hg
    obtain ⟨β,e,rfl⟩ := (he _ _).1 hg
    rw [ordinalSet_injective e]
  · intro a b g h ha hb
    obtain ⟨α,rfl,rfl⟩ := (he _ _).1 ha
    obtain ⟨β,rfl,rfl⟩ := (he _ _).1 hb
    let e := (GraphCode.ofGraphPresentation (F.obj (op β))).homEquiv (GraphCode.ofGraphPresentation (F.obj (op α)))
    simp only [MaterialMem,ordinalSet_mem_iff,ordinalSet_injective.eq_iff,← le_iff_lt_or_eq,isGraphHom_material]
    refine ⟨⟨fun hab => ⟨(e (F.map (homOfLE hab).op)).val,(e (F.map (homOfLE hab).op)).prop⟩,?_⟩,?_⟩
    · rintro ⟨f,hf⟩
      exact le_of_op_hom (F.preimage (e.symm ⟨f,hf⟩))
    · intro f t hf ht
      let h₁ := e.symm ⟨f,hf⟩
      let h₂ := e.symm ⟨t,ht⟩
      have eq : h₁ = h₂ := by rw [← F.map_preimage h₁,← F.map_preimage h₂]; congr 1; apply Subsingleton.elim
      have e2 : (⟨f,hf⟩ : ((G β).homSet (G α)).toSet) = ⟨t,ht⟩ := e.symm.injective eq
      exact congrArg Subtype.val e2

/-- WVP in every expansion generated by one class parameter is equivalent to WVP in the full class model. -/
theorem weakVopenka_iff_all_generated : WeakVopenka.{u} ↔
    ∀ D : Set ZFSet.{u}, ModelWVP MaterialMem (generatedClasses {D}) := by
  refine ⟨fun w _ => modelWVP_of_weakVopenka _ w,?_⟩
  intro w
  apply full_modelWVP_iff.1
  rintro ⟨D,_,h⟩
  exact w D ⟨D,parameters_in_generated {D} (Set.mem_singleton D),h⟩

end Cotorsion.GBC
