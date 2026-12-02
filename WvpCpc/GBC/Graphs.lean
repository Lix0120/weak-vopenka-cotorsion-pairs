import WvpCpc.GBC.Material
import WvpCpc.GraphGroups.Factorization
import WvpCpc.Tower.Members

namespace Cotorsion.GBC
open CategoryTheory InverseSystem.Material
universe u
noncomputable section

/-- A directed graph coded by its vertex set and edge relation. -/
structure GraphCode where
  vertices : ZFSet.{u}
  edges : ZFSet.{u}
  isRelation : edges ⊆ vertices.prod vertices

namespace GraphCode

def code (X : GraphCode.{u}) := ZFSet.pair X.vertices X.edges

theorem code_injective : Function.Injective code.{u} := by
  rintro ⟨v,e,h⟩ ⟨w,f,h'⟩ he
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.1 he
  rfl

def Preserves (X Y : GraphCode.{u}) (f : ZFSet.{u}) : Prop :=
  ∀ a b c d, ZFSet.pair a b ∈ X.edges → ZFSet.pair a c ∈ f → ZFSet.pair b d ∈ f →
    ZFSet.pair c d ∈ Y.edges

def homSet (X Y : GraphCode.{u}) := (ZFSet.funs X.vertices Y.vertices).sep (Preserves X Y)

@[simp] theorem mem_homSet {X Y : GraphCode.{u}} {f : ZFSet.{u}} :
    f ∈ homSet X Y ↔ ZFSet.IsFunc X.vertices Y.vertices f ∧ Preserves X Y f := by
  simp [homSet]

structure Presentation (X : GraphCode.{u}) (G : DirectedGraph.{u}) where
  val : G.Vertex ↪ ZFSet.{u}
  mem_iff : ∀ x, x ∈ X.vertices ↔ ∃ a, val a = x
  edge_iff : ∀ a b, ZFSet.pair (val a) (val b) ∈ X.edges ↔ G.graph.Adj a b

def ofGraph (G : DirectedGraph.{u}) : GraphCode.{u} where
  vertices := carrier G.Vertex
  edges := ZFSet.range fun e : {p : G.Vertex × G.Vertex // G.graph.Adj p.1 p.2} =>
    ZFSet.pair (element e.val.1) (element e.val.2)
  isRelation := by
    intro z hz
    obtain ⟨e,rfl⟩ := ZFSet.mem_range.mp hz
    exact ZFSet.pair_mem_prod.2 ⟨mem_carrier.2 ⟨_,rfl⟩,mem_carrier.2 ⟨_,rfl⟩⟩

def ofGraphPresentation (G : DirectedGraph.{u}) : Presentation (ofGraph G) G where
  val := ⟨element,element_injective⟩
  mem_iff _ := mem_carrier
  edge_iff a b := by
    change _ ∈ ZFSet.range _ ↔ _
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨⟨⟨x,y⟩,h⟩,e⟩
      obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.1 e
      exact element_injective e₁ ▸ element_injective e₂ ▸ h
    · exact fun h => ⟨⟨⟨a,b⟩,h⟩,rfl⟩

def toGraph (X : GraphCode.{u}) : DirectedGraph.{u} where
  Vertex := Members X.vertices
  graph := ⟨fun a b => ZFSet.pair (memberVal _ a) (memberVal _ b) ∈ X.edges⟩

def toGraphPresentation (X : GraphCode.{u}) : Presentation X X.toGraph where
  val := memberVal X.vertices
  mem_iff _ := ⟨exists_memberVal,fun ⟨a,e⟩ => e ▸ memberVal_mem _ a⟩
  edge_iff _ _ := Iff.rfl

namespace Presentation
variable {X Y : GraphCode.{u}} {G H : DirectedGraph.{u}} (P : X.Presentation G) (Q : Y.Presentation H)

theorem val_mem (a : G.Vertex) : P.val a ∈ X.vertices := (P.mem_iff _).2 ⟨a,rfl⟩

def encode (f : G ⟶ H) := graph P.val (fun a => Q.val (DirectedGraph.vertexMap f a))

theorem encode_mem (f : G ⟶ H) : encode P Q f ∈ X.homSet Y := by
  refine mem_homSet.2 ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
    exact ZFSet.pair_mem_prod.2 ⟨P.val_mem a,Q.val_mem _⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx
    refine ⟨Q.val (DirectedGraph.vertexMap f a),graph_mem.2 ⟨a,rfl,rfl⟩,?_⟩
    intro y hy
    obtain ⟨a',e,rfl⟩ := graph_mem.1 hy
    rw [P.val.injective e]
  · intro x y z w hxy hxz hyw
    obtain ⟨a,rfl,rfl⟩ := graph_mem.1 hxz
    obtain ⟨b,rfl,rfl⟩ := graph_mem.1 hyw
    exact (Q.edge_iff _ _).2 (f.map_rel' ((P.edge_iff _ _).1 hxy))

theorem encode_injective : Function.Injective (encode P Q) := by
  intro f g h
  apply RelHom.ext
  intro a
  apply Q.val.injective
  exact (app_graph P.val.injective a).symm.trans
    ((congrArg (fun t => app t (P.val a)) h).trans (app_graph P.val.injective a))

theorem encode_surjective (f : ZFSet.{u}) (hf : f ∈ X.homSet Y) :
    ∃ g : G ⟶ H, encode P Q g = f := by
  obtain ⟨⟨hprod,hfun⟩,hrel⟩ := mem_homSet.1 hf
  have h (a : G.Vertex) : ∃! b, ZFSet.pair (P.val a) (Q.val b) ∈ f := by
    obtain ⟨y,hy,hu⟩ := hfun (P.val a) (P.val_mem a)
    obtain ⟨b,rfl⟩ := (Q.mem_iff y).1 (ZFSet.pair_mem_prod.1 (hprod hy)).2
    exact ⟨b,hy,fun c hc => Q.val.injective (hu _ hc)⟩
  let g : G ⟶ H := ⟨fun a => (h a).choose,fun {a b} hab => (Q.edge_iff _ _).1
    (hrel _ _ _ _ ((P.edge_iff _ _).2 hab) (h a).choose_spec.1 (h b).choose_spec.1)⟩
  refine ⟨g,ZFSet.ext fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
    exact (h a).choose_spec.1
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 (hprod hz)
    obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx
    obtain ⟨b,rfl⟩ := (Q.mem_iff _).1 hy
    exact graph_mem.2 ⟨a,rfl,congrArg Q.val ((h a).choose_spec.2 b hz).symm⟩

/-- The set of all material graph homomorphisms. -/
def homEquiv : (G ⟶ H) ≃ (X.homSet Y).toSet :=
  Equiv.ofBijective (fun f => ⟨encode P Q f,encode_mem P Q f⟩)
    ⟨fun _ _ e => encode_injective P Q (congrArg Subtype.val e),fun ⟨f,hf⟩ => by
      obtain ⟨g,e⟩ := encode_surjective P Q f hf
      exact ⟨g,Subtype.ext e⟩⟩

end Presentation
end GraphCode
end
end Cotorsion.GBC
