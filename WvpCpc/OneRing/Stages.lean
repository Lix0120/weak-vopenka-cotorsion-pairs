import WvpCpc.OneRing.GraphModules
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace Cotorsion.OneRing
open CategoryTheory Cardinal Set
universe u
variable {κ : Cardinal.{u}} {X : DirectedGraph.{u}}

abbrev SmallSets (κ : Cardinal.{u}) (V : Type u) := {s : Set V // #s ≤ κ}

instance {V : Type u} [hκ : Fact (ℵ₀ ≤ κ)] : SemilatticeSup (SmallSets κ V) :=
  Subtype.semilatticeSup fun s t hs ht => (mk_union_le s t).trans ((add_le_add hs ht).trans_eq (add_eq_self hκ.out))
instance {V : Type u} : OrderBot (SmallSets κ V) where
  bot := ⟨∅,by simp⟩
  bot_le s := Set.empty_subset _

theorem upper_nat {V : Type u} (hκ : ℵ₀ ≤ κ) (f : ℕ → SmallSets κ V) : ∃ s, ∀ n, f n ≤ s := by
  have hs : #(⋃ n, (f n).val) ≤ κ := by
    have h := Cardinal.mk_iUnion_le_lift (fun n => (f n).val)
    simp only [Cardinal.lift_uzero,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.lift_aleph0] at h
    exact h.trans ((mul_le_mul' hκ (ciSup_le' fun n => (f n).prop)).trans_eq (Cardinal.mul_eq_self hκ))
  exact ⟨⟨_,hs⟩,fun n => Set.subset_iUnion (fun k => (f k).val) n⟩

namespace Stage
variable (X)

noncomputable def rep (s : SmallSets κ X.Vertex) : Graphs κ :=
  (exists_representative (X.inducedSubgraph s.val) s.prop).choose
noncomputable def iso (s : SmallSets κ X.Vertex) :
    (graphFunctor κ).obj (rep X s) ≅ X.inducedSubgraph s.val :=
  (exists_representative (X.inducedSubgraph s.val) s.prop).choose_spec.some

theorem iso_inj {A B : DirectedGraph.{u}} (e : A ≅ B) : Function.Injective (DirectedGraph.vertexMap e.hom) := by
  intro x y h
  have he (z : A.Vertex) : DirectedGraph.vertexMap e.inv (DirectedGraph.vertexMap e.hom z) = z :=
    congrFun (congrArg DirectedGraph.vertexMap e.hom_inv_id) z
  exact (he x).symm.trans ((congrArg (DirectedGraph.vertexMap e.inv) h).trans (he y))

def incl (s : SmallSets κ X.Vertex) : Inj (X.inducedSubgraph s.val) X :=
  ⟨(⟨Subtype.val,fun h => h⟩ : (X.inducedSubgraph s.val).graph.Adj →r X.graph.Adj),Subtype.val_injective⟩

noncomputable def embed (s : SmallSets κ X.Vertex) : Inj ((graphFunctor κ).obj (rep X s)) X :=
  injComp ⟨(iso X s).hom,iso_inj (iso X s)⟩ (incl X s)

noncomputable def skeletonArrow {A B : Graphs κ} (f : Inj ((graphFunctor κ).obj A) ((graphFunctor κ).obj B)) :
    A ⟶ B := (fromSkeleton _).preimage (⟨f.val,f.prop⟩ : SmallGraph.Hom _ _)

@[simp] theorem graphInj_skeletonArrow {A B : Graphs κ}
    (f : Inj ((graphFunctor κ).obj A) ((graphFunctor κ).obj B)) : graphInj (skeletonArrow f) = f := by
  apply Subtype.ext
  change (SmallGraph.inclusion κ).map ((fromSkeleton _).map ((fromSkeleton _).preimage _)) = _
  rw [Functor.map_preimage]
  rfl

theorem graphInj_ext {A B : Graphs κ} {a b : A ⟶ B} (h : (graphInj a).val = (graphInj b).val) : a = b := by
  apply (fromSkeleton _).map_injective
  apply SmallGraph.Hom.ext
  exact congrFun (congrArg DirectedGraph.vertexMap h)

def factorTo {Z : DirectedGraph.{u}} (f : Inj Z X) (s : SmallSets κ X.Vertex)
    (hf : Set.range (DirectedGraph.vertexMap f.val) ⊆ s.val) : Inj Z (X.inducedSubgraph s.val) :=
  ⟨(⟨fun z => ⟨DirectedGraph.vertexMap f.val z,hf ⟨z,rfl⟩⟩,
      fun h => (show Z.graph.Adj →r X.graph.Adj from f.val).map_rel h⟩ :
      Z.graph.Adj →r (X.inducedSubgraph s.val).graph.Adj),
    fun _ _ h => f.prop (congrArg Subtype.val h)⟩

noncomputable def factor {A : Graphs κ} (f : Inj ((graphFunctor κ).obj A) X) (s : SmallSets κ X.Vertex)
    (hf : Set.range (DirectedGraph.vertexMap f.val) ⊆ s.val) : A ⟶ rep X s :=
  skeletonArrow (injComp (factorTo X f s hf) ⟨(iso X s).inv,iso_inj (iso X s).symm⟩)

theorem factor_embed {A : Graphs κ} (f : Inj ((graphFunctor κ).obj A) X) (s : SmallSets κ X.Vertex)
    (hf : Set.range (DirectedGraph.vertexMap f.val) ⊆ s.val) : (graphInj (factor X f s hf)).val ≫ (embed X s).val = f.val := by
  rw [factor,graphInj_skeletonArrow]
  simp [injComp,embed]
  rfl

theorem embed_cancel {A : Graphs κ} {s : SmallSets κ X.Vertex} {a b : A ⟶ rep X s}
    (he : (graphInj a).val ≫ (embed X s).val = (graphInj b).val ≫ (embed X s).val) : a = b := by
  apply graphInj_ext
  apply RelHom.ext
  intro x
  exact (embed X s).prop (congrFun (congrArg DirectedGraph.vertexMap he) x)

theorem range_embed (s : SmallSets κ X.Vertex) :
    Set.range (DirectedGraph.vertexMap (embed X s).val) = s.val := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact (DirectedGraph.vertexMap (iso X s).hom a).prop
  · intro hx
    refine ⟨DirectedGraph.vertexMap (iso X s).inv ⟨x,hx⟩,?_⟩
    apply congrArg Subtype.val (congrFun (congrArg DirectedGraph.vertexMap (iso X s).inv_hom_id) ⟨x,hx⟩)

noncomputable def transition {s t : SmallSets κ X.Vertex} (h : s ≤ t) : rep X s ⟶ rep X t :=
  factor X (embed X s) t ((range_embed X s).symm ▸ h)

@[simp] theorem transition_embed {s t : SmallSets κ X.Vertex} (h : s ≤ t) :
    (graphInj (transition X h)).val ≫ (embed X t).val = (embed X s).val := factor_embed _ _ _ _

@[simp] theorem graphInj_id (A : Graphs κ) : (graphInj (𝟙 A)).val = 𝟙 _ := (graphFunctor κ).map_id _
@[simp] theorem graphInj_comp {A B C : Graphs κ} (a : A ⟶ B) (b : B ⟶ C) :
    (graphInj (a ≫ b)).val = (graphInj a).val ≫ (graphInj b).val := (graphFunctor κ).map_comp _ _

@[simp] theorem transition_self (s : SmallSets κ X.Vertex) : transition X (le_refl s) = 𝟙 _ := by
  apply embed_cancel X
  simp

theorem transition_comp {s t r : SmallSets κ X.Vertex} (h : s ≤ t) (h' : t ≤ r) :
    transition X h ≫ transition X h' = transition X (h.trans h') := by
  apply embed_cancel X
  simp

end Stage
end Cotorsion.OneRing
