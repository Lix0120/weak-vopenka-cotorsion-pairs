import WvpCpc.GBC.ColoringBounds
import WvpCpc.GBC.WilsonFilterExtension

namespace Cotorsion.GBC.Wilson
open DirectedSet BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- For a family in the filter indexed by a set of size at most κ, a filter member lies in every member of the family. -/
def FilterComplete (h : Model r classes) (κ F : M) := ∀ A, SubsetOf r A F → CardLE h A κ →
  ∃ b, r b F ∧ ∀ a, r a A → SubsetOf r b a

/-- The filter extension definition of ω₁-strong compactness at κ⁺. -/
def OmegaOneStronglyCompactSucc (N : NaturalNumbers h) (κ : M) := ∀ X F, FilterOn h X F → FilterComplete h κ F →
  ∃ U, UltraOn h X U ∧ SubsetOf r F U ∧ FilterComplete h N.set U

private theorem containsCone_class (D : M) : {p | ∃ a, r a D ∧ SubsetOf r (cone (h:=h) D a) p} ∈ classes := by
  apply h.exists_class
  exact h.class_conj (h.classMap_second.membership h (h.classMap_const D)) (h.subset_class (h.classMap_second.comp h (cone_class D)) h.classMap_first)

def coneFilter (D : M) := (h.separation _ (containsCone_class (h:=h) D) (h.powerSet D)).choose

theorem mem_coneFilter {D A : M} : r A (coneFilter (h:=h) D) ↔
    SubsetOf r A D ∧ ∃ a, r a D ∧ SubsetOf r (cone (h:=h) D a) A := by
  exact ((h.separation _ (containsCone_class (h:=h) D) (h.powerSet D)).choose_spec A).trans (and_congr_left' (h.mem_powerSet _ _))

theorem cone_mem_coneFilter {D a : M} (ma : r a D) : r (cone (h:=h) D a) (coneFilter (h:=h) D) :=
  mem_coneFilter.2 ⟨fun _ m => (mem_cone.1 m).1,a,ma,fun _ m => m⟩

theorem coneFilter_isFilter {D : M} (nonempty : ∃ x, r x D) (dir : Directed (r:=r) D) : FilterOn h D (coneFilter (h:=h) D) := by
  obtain ⟨a,ma⟩ := nonempty
  refine ⟨fun _ m => (mem_coneFilter.1 m).1,mem_coneFilter.2 ⟨fun _ m => m,a,ma,fun _ m => (mem_cone.1 m).1⟩,?_,?_,?_⟩
  · intro emp
    obtain ⟨_,v,mv,sub⟩ := mem_coneFilter.1 emp
    exact h.not_mem_empty v (sub v (mem_cone.2 ⟨mv,fun _ m => m⟩))
  · intro A mA B ab bD
    obtain ⟨_,b,mb,ba⟩ := mem_coneFilter.1 mA
    exact mem_coneFilter.2 ⟨bD,b,mb,fun x m => ab x (ba x m)⟩
  · intro A mA B mB
    obtain ⟨aD,x,mx,xa⟩ := mem_coneFilter.1 mA
    obtain ⟨_,y,my,yb⟩ := mem_coneFilter.1 mB
    obtain ⟨z,mz,xz,yz⟩ := dir x mx y my
    refine mem_coneFilter.2 ⟨fun i m => aD i (h.mem_interSet.1 m).1,z,mz,?_⟩
    intro i mi
    obtain ⟨iD,zi⟩ := mem_cone.1 mi
    exact h.mem_interSet.2 ⟨xa i (mem_cone.2 ⟨iD,fun j m => zi j (xz j m)⟩),yb i (mem_cone.2 ⟨iD,fun j m => zi j (yz j m)⟩)⟩

theorem coneFilter_complete {κ D : M}
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z) :
    FilterComplete h κ (coneFilter (h:=h) D) := by
  let R := {p | r (h.second p) D ∧ SubsetOf r (cone (h:=h) D (h.second p)) (h.first p)}
  have cr : R ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    (h.subset_class (h.classMap_second.comp h (cone_class D)) h.classMap_first)
  obtain ⟨b,cb,pick⟩ := h.choiceMap cr
  have rel (x y : M) : Rel r R x y ↔ r y D ∧ SubsetOf r (cone (h:=h) D y) x := by simp [R,h.rel_iff]
  have chosen {x : M} (mx : r x (coneFilter (h:=h) D)) : r (b x) D ∧ SubsetOf r (cone (h:=h) D (b x)) x := by
    obtain ⟨_,a,ma,sub⟩ := mem_coneFilter.1 mx
    exact (rel _ _).1 (pick x ⟨a,(rel _ _).2 ⟨ma,sub⟩⟩)
  intro A sub size
  obtain ⟨z,mz,ub⟩ := upper (h.classImage cb A) (fun x m => by
    obtain ⟨a,ma,rfl⟩ := (h.mem_classImage cb _ _).1 m
    exact (chosen (sub _ ma)).1) ((CardLE.image_le cb).trans size)
  refine ⟨cone (h:=h) D z,cone_mem_coneFilter mz,?_⟩
  intro a ma x mx
  obtain ⟨xD,zx⟩ := mem_cone.1 mx
  have bz := ub _ ((h.mem_classImage cb _ _).2 ⟨a,ma,rfl⟩)
  exact (chosen (sub _ ma)).2 x (mem_cone.2 ⟨xD,fun i m => zx i (bz i m)⟩)

theorem fine_ultrafilter_of_compact (N : NaturalNumbers h) {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (sc : OmegaOneStronglyCompactSucc N κ) (X : M) :
    let D := subsetsLE h κ X
    ∃ U, UltraOn h D U ∧ FilterComplete h N.set U ∧ ∀ a, r a D → r (cone (h:=h) D a) U := by
  let D := subsetsLE h κ X
  have emp : r h.emptySet D := (mem_subsetsLE h).2 ⟨fun x m => (h.not_mem_empty x m).elim,
    CardLE.of_subset (fun x m => (h.not_mem_empty x m).elim)⟩
  obtain ⟨U,ultra,incl,complete⟩ := sc D (coneFilter (h:=h) D) (coneFilter_isFilter ⟨_,emp⟩ (directed_subsetsLE N ok inf))
    (coneFilter_complete (fun _ sub size => upper_subsetsLE N ok inf sub size))
  exact ⟨U,ultra,complete,fun a ma => incl _ (cone_mem_coneFilter ma)⟩

end
end Cotorsion.GBC.Wilson
