import WvpCpc.GBC.GraphPresheaf
import WvpCpc.GBC.CofinalSections
import WvpCpc.GBC.QuotientSets
import WvpCpc.GBC.SubadditiveColorings
import WvpCpc.GBC.MaterialEvaluation

namespace Cotorsion.GBC.InternalModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

/-- A family of set-indexed diagrams of right modules. The parameter t and all stages are sets in the model. -/
structure DirectFamily (h : Model r classes) where
  index : M → M
  obj : M → M → Fields M
  map : M → M → M → M
  index_class : h.ClassMap index
  obj_class : ∀ n {t i : M → M}, h.ClassMap t → h.ClassMap i → h.ClassMap (fun x => obj (t x) (i x) n)
  map_class : ∀ {t i j : M → M}, h.ClassMap t → h.ClassMap i → h.ClassMap j → h.ClassMap (fun x => map (t x) (i x) (j x))

namespace DirectFamily
variable (D : DirectFamily h)
noncomputable section

structure Diagram (R : RingFields M) (t : M) : Prop where
  nonempty : ∃ i, r i (D.index t)
  directed : DirectedSet.Directed (r:=r) (D.index t)
  module : ∀ i, r i (D.index t) → RightModule h R (D.obj t i)
  linear : ∀ i, r i (D.index t) → ∀ j, r j (D.index t) → SubsetOf r i j → Linear h (R 0) (D.obj t i) (D.obj t j) (D.map t i j)
  identity : ∀ i, r i (D.index t) → ∀ x, r x (D.obj t i 0) → h.value (D.map t i i) x=x
  comp : ∀ i, r i (D.index t) → ∀ j, r j (D.index t) → ∀ l, r l (D.index t) → SubsetOf r i j → SubsetOf r j l →
    ∀ x, r x (D.obj t i 0) → h.value (D.map t j l) (h.value (D.map t i j) x)=h.value (D.map t i l) x

private def tagged (p : M) := h.imageWith h.classMap_id (h.second p) (D.obj (h.first p) (h.second p) 0)
private theorem tagged_class : h.ClassMap D.tagged := h.classMap_imageWith h.classMap_id h.classMap_second
  (D.obj_class 0 h.classMap_first h.classMap_second)

def points (t : M) := h.unionSet (h.imageWith D.tagged_class t (D.index t))

theorem points_class : h.ClassMap D.points :=
  (h.classMap_imageWith D.tagged_class h.classMap_id D.index_class).comp h h.classMap_unionSet

theorem mem_points {t p : M} : r p (D.points t) ↔ ∃ i, r i (D.index t) ∧ ∃ x, r x (D.obj t i 0) ∧ p=h.opair i x := by
  rw [points,h.mem_unionSet]
  constructor
  · rintro ⟨A,hA,hp⟩
    obtain ⟨i,hi,rfl⟩ := (h.mem_imageWith _).1 hA
    obtain ⟨x,hx,ex⟩ := (h.mem_imageWith h.classMap_id).1 hp
    exact ⟨i,hi,x,by simpa using hx,by simpa using ex.symm⟩
  · rintro ⟨i,hi,x,hx,rfl⟩
    refine ⟨_,(h.mem_imageWith _).2 ⟨i,hi,rfl⟩,(h.mem_imageWith h.classMap_id).2 ⟨x,?_,?_⟩⟩ <;> simp [hx]

def Agrees (t i x j y : M) := ∃ l, r l (D.index t) ∧ SubsetOf r i l ∧ SubsetOf r j l ∧ h.value (D.map t i l) x=h.value (D.map t j l) y

theorem agrees_class {t i x j y : M → M} (ct : h.ClassMap t) (ci : h.ClassMap i) (cx : h.ClassMap x) (cj : h.ClassMap j) (cy : h.ClassMap y) :
    {p | D.Agrees (t p) (i p) (x p) (j p) (y p)} ∈ classes := by
  have a := h.classMap_first
  have b := h.classMap_second
  have t' := a.comp h ct
  have i' := a.comp h ci
  have j' := a.comp h cj
  have v := ((D.map_class t' i' b).apply h (a.comp h cx)).equalizer h ((D.map_class t' j' b).apply h (a.comp h cy))
  have c := h.class_conj (b.membership h (t'.comp h D.index_class)) (h.class_conj (h.subset_class i' b) (h.class_conj (h.subset_class j' b) v))
  apply h.exists_class (P:=fun p l => r l (D.index (t p)) ∧ SubsetOf r (i p) l ∧ SubsetOf r (j p) l ∧
    h.value (D.map (t p) (i p) l) (x p)=h.value (D.map (t p) (j p) l) (y p)) c

private theorem eq_class : {p | D.Agrees (h.first p) (h.first (h.first (h.second p))) (h.second (h.first (h.second p)))
    (h.first (h.second (h.second p))) (h.second (h.second (h.second p)))} ∈ classes :=
  D.agrees_class h.classMap_first ((h.classMap_second.comp h h.classMap_first).comp h h.classMap_first)
    ((h.classMap_second.comp h h.classMap_first).comp h h.classMap_second) ((h.classMap_second.comp h h.classMap_second).comp h h.classMap_first)
    ((h.classMap_second.comp h h.classMap_second).comp h h.classMap_second)

def relation (t : M) := h.classSection D.eq_class t (h.product (D.points t) (D.points t))

theorem relation_class : h.ClassMap D.relation := h.classMap_classSection D.eq_class h.classMap_id (h.classMap_product D.points_class D.points_class)

theorem mem_relation {t a b : M} : r (h.opair a b) (D.relation t) ↔ r a (D.points t) ∧ r b (D.points t) ∧
    D.Agrees t (h.first a) (h.second a) (h.first b) (h.second b) := by
  simp only [relation,h.mem_classSection,h.pair_mem_product,Set.mem_setOf_eq,h.first_pair,h.second_pair,and_assoc]

def colimit (t : M) := h.quotient (D.points t) (D.relation t)

theorem colimit_class : h.ClassMap D.colimit := (h.classMap_quotientMap D.points_class D.relation_class).comp h h.classMap_range

def ι (t i x : M) := h.relationClass (D.points t) (D.relation t) (h.opair i x)

theorem ι_class {t i x : M → M} (ct : h.ClassMap t) (ci : h.ClassMap i) (cx : h.ClassMap x) :
    h.ClassMap (fun p => D.ι (t p) (i p) (x p)) := h.classMap_relationClass (ct.comp h D.points_class) (ct.comp h D.relation_class) (ci.pair h cx)

theorem mem_colimit {t z : M} : r z (D.colimit t) ↔ ∃ i, r i (D.index t) ∧ ∃ x, r x (D.obj t i 0) ∧ z=D.ι t i x := by
  rw [colimit,h.mem_quotient]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_points.1 ha
    exact ⟨i,hi,x,hx,rfl⟩
  · rintro ⟨i,hi,x,hx,rfl⟩
    exact ⟨_,D.mem_points.2 ⟨i,hi,x,hx,rfl⟩,rfl⟩

theorem ι_mem {t i x : M} (hi : r i (D.index t)) (hx : r x (D.obj t i 0)) : r (D.ι t i x) (D.colimit t) :=
  D.mem_colimit.2 ⟨i,hi,x,hx,rfl⟩

variable {D} {R : RingFields M} {t : M} (G : D.Diagram R t)

include G in
theorem agrees_trans {i x j y l z : M} (hi : r i (D.index t)) (hx : r x (D.obj t i 0))
    (hj : r j (D.index t)) (hy : r y (D.obj t j 0)) (hl : r l (D.index t)) (hz : r z (D.obj t l 0))
    (a : D.Agrees t i x j y) (b : D.Agrees t j y l z) : D.Agrees t i x l z := by
  obtain ⟨u,mu,iu,ju,e⟩ := a
  obtain ⟨v,mv,jv,lv,d⟩ := b
  obtain ⟨w,mw,uw,vw⟩ := G.directed _ mu _ mv
  refine ⟨w,mw,fun q hq => uw q (iu q hq),fun q hq => vw q (lv q hq),?_⟩
  calc
    _ = h.value (D.map t u w) (h.value (D.map t i u) x) := (G.comp _ hi _ mu _ mw iu uw _ hx).symm
    _ = h.value (D.map t j w) y := (congrArg (h.value (D.map t u w)) e).trans (G.comp _ hj _ mu _ mw ju uw _ hy)
    _ = h.value (D.map t v w) (h.value (D.map t j v) y) := (G.comp _ hj _ mv _ mw jv vw _ hy).symm
    _ = h.value (D.map t l w) z := (congrArg (h.value (D.map t v w)) d).trans (G.comp _ hl _ mv _ mw lv vw _ hz)

include G in
theorem setoid : h.SetoidOn (D.points t) (D.relation t) := by
  refine ⟨?_,?_,?_⟩
  · intro a ma
    obtain ⟨i,hi,x,_,rfl⟩ := D.mem_points.1 ma
    exact D.mem_relation.2 ⟨ma,ma,by simpa using (show D.Agrees t i x i x from ⟨i,hi,fun _ m => m,fun _ m => m,rfl⟩)⟩
  · intro a ma b mb ab
    obtain ⟨u,mu,au,bu,e⟩ := (D.mem_relation.1 ab).2.2
    exact D.mem_relation.2 ⟨mb,ma,u,mu,bu,au,e.symm⟩
  · intro a ma b mb c mc ab bc
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_points.1 ma
    obtain ⟨j,hj,y,hy,rfl⟩ := D.mem_points.1 mb
    obtain ⟨l,hl,z,hz,rfl⟩ := D.mem_points.1 mc
    have e := (D.mem_relation.1 ab).2.2
    have d := (D.mem_relation.1 bc).2.2
    simp only [h.first_pair,h.second_pair] at e d
    exact D.mem_relation.2 ⟨ma,mc,by simpa using agrees_trans G hi hx hj hy hl hz e d⟩

include G
theorem ι_eq_iff {i x j y : M} (hi : r i (D.index t)) (hx : r x (D.obj t i 0))
    (hj : r j (D.index t)) (hy : r y (D.obj t j 0)) : D.ι t i x=D.ι t j y ↔ D.Agrees t i x j y := by
  have a := D.mem_points.2 ⟨i,hi,x,hx,rfl⟩
  have b := D.mem_points.2 ⟨j,hj,y,hy,rfl⟩
  simp only [ι,h.relationClass_eq (setoid G) a b,D.mem_relation,h.first_pair,h.second_pair,a,b,true_and]

theorem ι_map {i j x : M} (hi : r i (D.index t)) (hj : r j (D.index t)) (ij : SubsetOf r i j) (hx : r x (D.obj t i 0)) :
    D.ι t j (h.value (D.map t i j) x)=D.ι t i x :=
  (ι_eq_iff G hj (h.value_mem (G.linear _ hi _ hj ij).func hx) hi hx).2
    ⟨j,hj,fun _ m => m,ij,G.identity _ hj _ (h.value_mem (G.linear _ hi _ hj ij).func hx)⟩

theorem ι_injective (mono : ∀ i, r i (D.index t) → ∀ j, r j (D.index t) → SubsetOf r i j →
    Injection h (D.obj t i 0) (D.obj t j 0) (D.map t i j)) {i x y : M} (hi : r i (D.index t)) (hx : r x (D.obj t i 0))
    (hy : r y (D.obj t i 0)) (eq : D.ι t i x=D.ι t i y) : x=y := by
  obtain ⟨j,hj,ij,_,e⟩ := (ι_eq_iff G hi hx hi hy).1 eq
  exact (mono _ hi _ hj ij).inj _ hx _ hy e

end
end DirectFamily
end Cotorsion.GBC.InternalModule
