import WvpCpc.GBC.CofinalSections
import WvpCpc.GBC.CardinalBounds

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section

def IsFinite (A : M) := ∃ n, N.HasSize A n

theorem isFinite_class {A : M → M} (ca : h.ClassMap A) : {p | N.IsFinite (A p)} ∈ classes :=
  h.exists_class (N.hasSize_class (h.classMap_first.comp h ca) h.classMap_second)

theorem IsFinite.of_cardLE {A B : M} (small : N.IsFinite B) (le : CardLE h A B) : N.IsFinite A := by
  obtain ⟨_,hn,_,_,onto⟩ := small
  obtain ⟨_,back,_⟩ := onto.section_injection
  obtain ⟨_,inj⟩ := le
  exact N.hasSize_of_injection hn (inj.then_inj back)

theorem IsFinite.countable {A : M} (sm : N.IsFinite A) : CardLE h A N.set := by
  obtain ⟨_,hn,_,_,onto⟩ := sm
  obtain ⟨_,back,_⟩ := onto.section_injection
  exact (show CardLE h _ _ from ⟨_,back⟩).trans (CardLE.of_subset (N.ordinal.1 _ hn))

theorem IsFinite.subset {A B : M} (sm : N.IsFinite B) (sub : SubsetOf r A B) : N.IsFinite A :=
  sm.of_cardLE N (CardLE.of_subset sub)

theorem finite_nat {n : M} (hn : r n N.set) : N.IsFinite n :=
  N.hasSize_of_injection hn (ModelOps.inclusion_injection h (fun _ m => m))

theorem max_bound {a b : M} (ma : r a N.set) (mb : r b N.set) :
    ∃ n, r n N.set ∧ SubsetOf r a n ∧ SubsetOf r b n := by
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal ma) (Model.ordinal_mem N.ordinal mb) with lt|eq|gt
  · exact ⟨b,mb,(Model.ordinal_mem N.ordinal mb).1 _ lt,fun _ m => m⟩
  · exact ⟨a,ma,fun _ m => m,eq ▸ fun _ m => m⟩
  · exact ⟨a,ma,fun _ m => m,(Model.ordinal_mem N.ordinal ma).1 _ gt⟩

theorem IsFinite.bound {A : M} (sm : N.IsFinite A) (sub : SubsetOf r A N.set) :
    ∃ n, r n N.set ∧ SubsetOf r A n := by
  let F := h.classImage h.classMap_successor A
  have small := sm.of_cardLE N (CardLE.image_le h.classMap_successor)
  obtain ⟨_,size⟩ := small
  refine ⟨h.unionSet F,N.finite_sup_mem size (fun i mi => ?_),fun i mi => ?_⟩
  · obtain ⟨a,ma,rfl⟩ := (h.mem_classImage h.classMap_successor _ _).1 mi
    exact N.succ (sub a ma)
  · exact (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage h.classMap_successor _ _).2 ⟨i,mi,rfl⟩,
      (h.mem_successor _ _).2 (Or.inl rfl)⟩

theorem IsFinite.union {A B : M} (a : N.IsFinite A) (b : N.IsFinite B) : N.IsFinite (h.unionPair A B) := by
  obtain ⟨f,inj⟩ := CardLE.union_pair N N.ordinal (fun _ m => m) (a.countable N) (b.countable N)
  let cf := (h.classMap_const f).apply h h.classMap_id
  have bound {S : M} (small : N.IsFinite S) (sub : SubsetOf r S (h.unionPair A B)) :
      ∃ n, r n N.set ∧ ∀ i, r i S → r (h.value f i) n := by
    obtain ⟨n,hn,bnd⟩ := (small.of_cardLE N (CardLE.image_le cf)).bound N (fun _ m => by
      obtain ⟨i,mi,rfl⟩ := (h.mem_classImage cf _ _).1 m
      exact h.value_mem inj.func (sub i mi))
    exact ⟨n,hn,fun i mi => bnd _ ((h.mem_classImage cf _ _).2 ⟨i,mi,rfl⟩)⟩
  obtain ⟨u,hu,au⟩ := bound a (fun _ m => h.mem_unionPair.2 (Or.inl m))
  obtain ⟨v,hv,bv⟩ := bound b (fun _ m => h.mem_unionPair.2 (Or.inr m))
  obtain ⟨n,hn,un,vn⟩ := N.max_bound hu hv
  exact N.hasSize_of_injection hn (show Injection h _ n f from ⟨h.IsFunction_of_values inj.func
    (fun i mi => (h.mem_unionPair.1 mi).elim (fun m => un _ (au i m)) (fun m => vn _ (bv i m))),inj.inj⟩)

theorem finite_indexed_union {F : M → M} (cf : h.ClassMap F) (sm : ∀ i, r i N.set → N.IsFinite (F i))
    {n : M} (mn : r n N.set) : N.IsFinite (h.unionSet (h.classImage cf n)) := by
  have cl := N.isFinite_class ((h.classMap_classImage cf h.classMap_id).comp h h.classMap_unionSet)
  apply N.induction_class cl _ _ n mn
  · apply (N.finite_nat N.zero).subset N
    intro x mx
    obtain ⟨S,ms,_⟩ := (h.mem_unionSet _ _).1 mx
    obtain ⟨y,my,_⟩ := (h.mem_classImage cf _ _).1 ms
    exact (h.not_mem_empty _ my).elim
  · intro i mi ih
    apply (IsFinite.union N ih (sm _ mi)).subset N
    intro x mx
    obtain ⟨S,ms,xs⟩ := (h.mem_unionSet _ _).1 mx
    obtain ⟨j,mj,rfl⟩ := (h.mem_classImage cf _ _).1 ms
    rcases (h.mem_successor _ _).1 mj with rfl | ji
    · exact h.mem_unionPair.2 (Or.inr xs)
    · exact h.mem_unionPair.2 (Or.inl ((h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cf _ _).2 ⟨_,ji,rfl⟩,xs⟩))

end
end Cotorsion.GBC.Wilson.NaturalNumbers
