import WvpCpc.OneRing.Stages

namespace Cotorsion.OneRing.Stage
open CategoryTheory Cardinal Set DirectedGraph
universe u
variable {κ : Cardinal.{u}} (X : DirectedGraph.{u})

noncomputable def atVertex (s : SmallSets κ X.Vertex) {x : X.Vertex} (hx : x ∈ s.val) :
    ((graphFunctor κ).obj (rep X s)).Vertex := vertexMap (iso X s).inv ⟨x,hx⟩

@[simp] theorem embed_atVertex (s : SmallSets κ X.Vertex) {x : X.Vertex} (hx : x ∈ s.val) :
    vertexMap (embed X s).val (atVertex X s hx) = x :=
  congrArg Subtype.val (congrFun (congrArg vertexMap (iso X s).inv_hom_id) ⟨x,hx⟩)

theorem transition_atVertex {s t : SmallSets κ X.Vertex} (h : s ≤ t) {x : X.Vertex} (hx : x ∈ s.val) :
    vertexMap (graphInj (transition X h)).val (atVertex X s hx) = atVertex X t (h hx) := by
  apply (embed X t).prop
  change vertexMap ((graphInj (transition X h)).val ≫ (embed X t).val) _ = _
  rw [transition_embed,embed_atVertex,embed_atVertex]

variable [Fact (ℵ₀ ≤ κ)]

def one (x : X.Vertex) : SmallSets κ X.Vertex := ⟨{x},by simpa using (one_le_aleph0.trans (Fact.out (p := ℵ₀ ≤ κ)))⟩

theorem glue {Y : DirectedGraph.{u}}
    (f : ∀ s : SmallSets κ X.Vertex, (graphFunctor κ).obj (rep X s) ⟶ Y)
    (hf : ∀ s t (h : s ≤ t), (graphInj (transition X h)).val ≫ f t = f s) :
    ∃ l : X ⟶ Y, (∀ s, (embed X s).val ≫ l = f s) ∧
      ((∀ s, Function.Injective (vertexMap (f s))) → Function.Injective (vertexMap l)) := by
  let funV (x : X.Vertex) := vertexMap (f (one (κ := κ) X x)) (atVertex X _ (mem_singleton x))
  have val {s : SmallSets κ X.Vertex} {x : X.Vertex} (hx : x ∈ s.val) :
      funV x = vertexMap (f s) (atVertex X s hx) := by
    have h : one (κ := κ) X x ≤ s := Set.singleton_subset_iff.mpr hx
    change vertexMap (f (one (κ := κ) X x)) _ = _
    rw [← hf _ _ h]
    change vertexMap (f s) (vertexMap (graphInj (transition X h)).val _) = _
    rw [transition_atVertex]
  have supMem (x y : X.Vertex) : x ∈ (one (κ := κ) X x ⊔ one (κ := κ) X y).val ∧ y ∈ (one (κ := κ) X x ⊔ one (κ := κ) X y).val :=
    ⟨(show one (κ := κ) X x ≤ one (κ := κ) X x ⊔ one (κ := κ) X y from le_sup_left) (mem_singleton x),
      (show one (κ := κ) X y ≤ one (κ := κ) X x ⊔ one (κ := κ) X y from le_sup_right) (mem_singleton y)⟩
  let l : X ⟶ Y := (⟨funV,fun {x y} edge => by
    obtain ⟨hx,hy⟩ := supMem x y
    rw [val hx,val hy]
    apply (show _ →r Y.graph.Adj from f _).map_rel
    apply (show _ →r _ from (iso X _).inv).map_rel
    exact edge⟩ : X.graph.Adj →r Y.graph.Adj)
  refine ⟨l,fun s => RelHom.ext (fun z => ?_),fun hi x y eq => ?_⟩
  · let x := vertexMap (embed X s).val z
    have hx : x ∈ s.val := range_embed X s ▸ Set.mem_range_self z
    change funV x = _
    rw [val hx]
    exact congrArg (vertexMap (f s)) ((embed X s).prop (embed_atVertex X s hx))
  · obtain ⟨hx,hy⟩ := supMem x y
    change funV x = funV y at eq
    rw [val hx,val hy] at eq
    have e := hi _ eq
    exact (embed_atVertex X _ hx).symm.trans ((congrArg (vertexMap (embed X _).val) e).trans (embed_atVertex X _ hy))

end Cotorsion.OneRing.Stage
