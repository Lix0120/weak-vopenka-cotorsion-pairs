import WvpCpc.Tower.Graph
import Mathlib.CategoryTheory.Skeletal
import Mathlib.SetTheory.Ordinal.Arithmetic

namespace Cotorsion.OneRing
open CategoryTheory Cardinal Set
universe u

/-- A graph on a subset of the fixed cardinal. -/
structure SmallGraph (κ : Cardinal.{u}) where
  vertices : Set κ.out
  edges : Set (κ.out × κ.out)

namespace SmallGraph
variable {κ : Cardinal.{u}}

def graph (X : SmallGraph κ) : DirectedGraph.{u} :=
  ⟨X.vertices,⟨fun x y => (x.val,y.val) ∈ X.edges⟩⟩

structure Hom (X Y : SmallGraph κ) where
  hom : X.graph.graph.Adj →r Y.graph.graph.Adj
  injective : Function.Injective hom

@[ext] theorem Hom.ext {X Y : SmallGraph κ} {f g : Hom X Y} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  cases f; cases g; congr; exact RelHom.ext h

instance : SmallCategory (SmallGraph κ) where
  Hom := Hom
  id X := ⟨RelHom.id _,Function.injective_id⟩
  comp f g := ⟨g.hom.comp f.hom,g.injective.comp f.injective⟩

def inclusion (κ : Cardinal.{u}) : SmallGraph κ ⥤ DirectedGraph.{u} where
  obj := graph
  map f := f.hom

theorem exists_iso (X : DirectedGraph.{u}) (h : #X.Vertex ≤ κ) :
    ∃ Y : SmallGraph κ, Nonempty (Y.graph ≅ X) := by
  obtain ⟨f⟩ : Nonempty (X.Vertex ↪ κ.out) := h.trans_eq (Cardinal.mk_out κ).symm
  let e := Equiv.ofInjective f f.injective
  let Y : SmallGraph κ := ⟨Set.range f,fun p => ∃ (ha : p.1 ∈ Set.range f) (hb : p.2 ∈ Set.range f),
    X.graph.Adj (e.symm ⟨p.1,ha⟩) (e.symm ⟨p.2,hb⟩)⟩
  let a : Y.graph ⟶ X := (⟨e.symm,fun ⟨_,_,h⟩ => h⟩ : Y.graph.graph.Adj →r X.graph.Adj)
  let b : X ⟶ Y.graph := (⟨e,fun {x y} h => ⟨(e x).prop,(e y).prop,by simpa using h⟩⟩ : X.graph.Adj →r Y.graph.graph.Adj)
  exact ⟨Y,⟨⟨a,b,RelHom.ext (fun x => e.apply_symm_apply x),RelHom.ext (fun x => e.symm_apply_apply x)⟩⟩⟩

end SmallGraph

/-- The category of representatives and injective graph homomorphisms. -/
abbrev Graphs (κ : Cardinal.{u}) := Skeleton (SmallGraph κ)

noncomputable def graphFunctor (κ : Cardinal.{u}) : Graphs κ ⥤ DirectedGraph.{u} :=
  fromSkeleton _ ⋙ SmallGraph.inclusion κ

noncomputable def complete (κ : Cardinal.{u}) : Graphs κ :=
  toSkeleton (⟨Set.univ,Set.univ⟩ : SmallGraph κ)

theorem hom_complete {κ : Cardinal.{u}} (x : Graphs κ) : Nonempty (x ⟶ complete κ) := by
  let m : (fromSkeleton _).obj x ⟶ (⟨Set.univ,Set.univ⟩ : SmallGraph κ) :=
    ⟨⟨fun a => ⟨a.val,Set.mem_univ _⟩,fun _ => Set.mem_univ _⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : (Set.univ : Set κ.out) => a.val) h)⟩
  exact ⟨(fromSkeleton _).preimage (m ≫ (preCounitIso _).inv)⟩

theorem exists_representative {κ : Cardinal.{u}} (X : DirectedGraph.{u}) (h : #X.Vertex ≤ κ) :
    ∃ Y : Graphs κ, Nonempty ((graphFunctor κ).obj Y ≅ X) := by
  obtain ⟨Y,⟨e⟩⟩ := SmallGraph.exists_iso X h
  exact ⟨toSkeleton Y,⟨(SmallGraph.inclusion κ).mapIso (preCounitIso Y) ≪≫ e⟩⟩

open Opposite Order
variable (H : (Ordinal.{u})ᵒᵖ ⥤ DirectedGraph.{u}) [H.Full]

/-- For every κ, the indices of graphs with at most κ vertices are bounded in the ordinals. -/
theorem bounded_small_indices (κ : Cardinal.{u}) :
    BddAbove {i : Ordinal.{u} | #(H.obj (op i)).Vertex ≤ κ} := by
  let I := {i : Ordinal.{u} // #(H.obj (op i)).Vertex ≤ κ}
  choose code isocode using fun i : I => SmallGraph.exists_iso _ i.prop
  have hinj : Function.Injective code := by
    intro i j he
    let e : H.obj (op i.val) ≅ H.obj (op j.val) :=
      (isocode i).some.symm ≪≫ eqToIso (congrArg SmallGraph.graph he) ≪≫ (isocode j).some
    exact Subtype.ext (le_antisymm (le_of_op_hom (H.preimage e.inv)) (le_of_op_hom (H.preimage e.hom)))
  letI : Small.{u} I := small_of_injective hinj
  exact @Ordinal.bddAbove_of_small {i : Ordinal.{u} | #(H.obj (op i)).Vertex ≤ κ} (inferInstanceAs (Small.{u} I))

theorem exists_larger (κ : Cardinal.{u}) (i : Ordinal.{u}) :
    ∃ j : Ordinal.{u}, i < j ∧ κ < #(H.obj (op j)).Vertex := by
  obtain ⟨b,hb⟩ := bounded_small_indices H κ
  let j := succ (max i b)
  exact ⟨j,(le_max_left _ _).trans_lt (lt_succ _),lt_of_not_ge (fun hj =>
    (not_le_of_gt ((le_max_right i b).trans_lt (lt_succ _))) (hb hj))⟩

/-- The subsequence in the proof of Theorem 2.1 has strictly increasing cardinalities above κ. -/
theorem exists_increasing_subsequence (κ : Cardinal.{u}) :
    ∃ f : Ordinal.{u} → Ordinal.{u}, StrictMono f ∧ StrictMono (fun i => #(H.obj (op (f i))).Vertex) ∧
      ∀ i, κ < #(H.obj (op (f i))).Vertex := by
  let step (i : Ordinal.{u}) (v : ∀ k : Ordinal.{u}, k < i → Ordinal.{u}) :=
    (exists_larger H (max κ (⨆ k : Set.Iio i, #(H.obj (op (v k.val k.prop))).Vertex))
      (⨆ k : Set.Iio i, v k.val k.prop)).choose
  let f : Ordinal.{u} → Ordinal.{u} := wellFounded_lt.fix step
  have hf (i : Ordinal.{u}) : f i = step i (fun k _ => f k) := WellFounded.fix_eq _ _ _
  have bound (i : Ordinal.{u}) : (⨆ k : Set.Iio i, f k.val) < f i ∧
      max κ (⨆ k : Set.Iio i, #(H.obj (op (f k.val))).Vertex) < #(H.obj (op (f i))).Vertex := by
    obtain ⟨h₁,h₂⟩ := (exists_larger H (max κ (⨆ k : Set.Iio i, #(H.obj (op (f k.val))).Vertex)) (⨆ k : Set.Iio i, f k.val)).choose_spec
    exact ⟨h₁.trans_eq (hf i).symm,h₂.trans_eq (congrArg (fun k => #(H.obj (op k)).Vertex) (hf i).symm)⟩
  refine ⟨f,fun i j hij => ?_,fun i j hij => ?_,fun i => (le_max_left _ _).trans_lt (bound i).2⟩
  · exact (Ordinal.le_iSup (fun k : Set.Iio j => f k.val) ⟨i,hij⟩).trans_lt (bound j).1
  · exact ((le_ciSup (Cardinal.bddAbove_range (fun k : Set.Iio j => #(H.obj (op (f k.val))).Vertex)) ⟨i,hij⟩).trans
      (le_max_right _ _)).trans_lt (bound j).2

end Cotorsion.OneRing
