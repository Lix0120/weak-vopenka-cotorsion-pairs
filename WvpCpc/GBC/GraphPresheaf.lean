import WvpCpc.GBC.GraphInjections
import WvpCpc.GBC.GraphThinning

namespace Cotorsion.GBC
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace Model
variable (h)

def imageWith {f : M → M} (cf : h.ClassMap f) (a X : M) := h.range (h.table f cf a X)

theorem mem_imageWith {f : M → M} (cf : h.ClassMap f) {a X y : M} :
    r y (h.imageWith cf a X) ↔ ∃ x, r x X ∧ f (h.opair a x) = y := by
  rw [imageWith,h.mem_range]
  constructor
  · rintro ⟨i,e⟩
    obtain ⟨x,hx,ep⟩ := (h.mem_table cf _ _ _).1 (h.graphEntry_iff.1 e)
    exact ⟨x,hx,(h.opair_inj ep).2.symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,h.graphEntry_iff.2 ((h.mem_table cf _ _ _).2 ⟨x,hx,rfl⟩)⟩

theorem classMap_imageWith {f a X : M → M} (cf : h.ClassMap f) (ca : h.ClassMap a) (cX : h.ClassMap X) :
    h.ClassMap (fun z => h.imageWith cf (a z) (X z)) :=
  (ClassMap.table_params h cf ca cX).comp h h.classMap_range

end Model
namespace ReverseGraphSystem
variable (T : ReverseGraphSystem h)

private def prior (z : M) := h.imageWith h.classMap_id (h.second z) (graphInjections h (h.first z) (T.obj (h.second z)))
private theorem prior_class : h.ClassMap T.prior :=
  h.classMap_imageWith h.classMap_id h.classMap_second (classMap_graphInjections h h.classMap_first (h.classMap_second.comp h T.obj_class))

/-- The disjoint union of Hom(C,Hᵢ), Inj(C,H₀), and the earlier Inj(C,Hⱼ) of §2.
Here H₀ is the complete graph on X and the ordinal indices enumerate the subsequent stages. -/
def presheaf (X i C : M) :=
  let homs := h.imageWith h.classMap_id h.emptySet (graphHoms h C (T.obj i))
  let base := h.imageWith h.classMap_id h.emptySet (graphInjections h C (completeGraph h X))
  let one := h.successor h.emptySet
  let earlier := h.unionSet (h.imageWith T.prior_class C i)
  h.unionPair homs (h.imageWith h.classMap_id one (h.unionPair base (h.imageWith h.classMap_id one earlier)))

theorem presheaf_class (X : M) {i C : M → M} (ci : h.ClassMap i) (cc : h.ClassMap C) :
    h.ClassMap (fun z => T.presheaf X (i z) (C z)) := by
  let tag {g : M → M} (a : M) (cg : h.ClassMap g) := h.classMap_imageWith h.classMap_id (h.classMap_const a) cg
  have homs := tag h.emptySet (classMap_graphHoms h cc (ci.comp h T.obj_class))
  have base := tag h.emptySet (classMap_graphInjections h cc (h.classMap_const (completeGraph h X)))
  have earlier := (h.classMap_imageWith T.prior_class cc ci).comp h h.classMap_unionSet
  let one := h.successor h.emptySet
  exact h.classMap_unionPair homs (tag one (h.classMap_unionPair base (tag one earlier)))

theorem mem_presheaf {X i C z : M} : r z (T.presheaf X i C) ↔
    (∃ f, IsGraphHom r C (T.obj i) f ∧ h.opair h.emptySet f = z) ∨
    (∃ f, r f (graphInjections h C (completeGraph h X)) ∧
      h.opair (h.successor h.emptySet) (h.opair h.emptySet f) = z) ∨
    ∃ j, r j i ∧ ∃ f, r f (graphInjections h C (T.obj j)) ∧
      h.opair (h.successor h.emptySet) (h.opair (h.successor h.emptySet) (h.opair j f)) = z := by
  have prior (p : M) : r p (h.unionSet (h.imageWith T.prior_class C i)) ↔
      ∃ j, r j i ∧ ∃ f, r f (graphInjections h C (T.obj j)) ∧ h.opair j f = p := by
    rw [h.mem_unionSet]
    constructor
    · rintro ⟨s,hs,hp⟩
      obtain ⟨j,hj,rfl⟩ := (h.mem_imageWith _).1 hs
      refine ⟨j,hj,?_⟩
      simpa only [ReverseGraphSystem.prior,h.first_pair,h.second_pair,h.mem_imageWith,id_eq] using hp
    · rintro ⟨j,hj,f,hf,rfl⟩
      refine ⟨_,(h.mem_imageWith _).2 ⟨j,hj,rfl⟩,?_⟩
      simpa only [ReverseGraphSystem.prior,h.first_pair,h.second_pair,h.mem_imageWith,id_eq] using
        (show ∃ f', r f' (graphInjections h C (T.obj j)) ∧ h.opair j f' = h.opair j f from ⟨f,hf,rfl⟩)
  simp only [presheaf,h.mem_unionPair,h.mem_imageWith,mem_graphHoms,id_eq,prior]
  constructor
  · rintro (hom | ⟨p,(⟨f,hf,rfl⟩ | ⟨q,⟨j,hj,f,hf,rfl⟩,rfl⟩),rfl⟩)
    · exact Or.inl hom
    · exact Or.inr (Or.inl ⟨f,hf,rfl⟩)
    · exact Or.inr (Or.inr ⟨j,hj,f,hf,rfl⟩)
  · rintro (hom | ⟨f,hf,rfl⟩ | ⟨j,hj,f,hf,rfl⟩)
    · exact Or.inl hom
    · exact Or.inr ⟨_,Or.inl ⟨f,hf,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,Or.inr ⟨_,⟨j,hj,f,hf,rfl⟩,rfl⟩,rfl⟩

/-- The value of Fᵢ on Hⱼ has one element. -/
theorem unique_presheaf {X : M}
    (large : ∀ i, OrdinalIn r i → ∀ f, ¬ Injection h (h.first (T.obj i)) X f)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬ Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {i j : M} (oi : OrdinalIn r i) (oj : OrdinalIn r j) :
    ∃! z, r z (T.presheaf X i (T.obj j)) := by
  have base (f : M) (hf : r f (graphInjections h (T.obj j) (completeGraph h X))) : False := by
    apply large _ oj f
    simpa only [completeGraph,h.first_pair] using ((mem_graphInjections h).1 hf).2
  have eqstage {l f : M} (ol : OrdinalIn r l) (hf : r f (graphInjections h (T.obj j) (T.obj l))) : j = l := by
    obtain ⟨hom,inj⟩ := (mem_graphInjections h).1 hf
    rcases h.ordinal_trichotomy oj ol with jl | e | lj
    · exact (T.no_up _ _ ol jl f hom).elim
    · exact e
    · exact (inc _ oj _ lj f inj).elim
  by_cases ij : r i j ∨ i = j
  · let f := T.map i j
    have hom := T.hom i j oj ij
    refine ⟨_,T.mem_presheaf.2 (Or.inl ⟨f,hom,rfl⟩),?_⟩
    intro z hz
    rcases T.mem_presheaf.1 hz with ⟨g,hg,rfl⟩ | ⟨g,hg,_⟩ | ⟨l,li,g,hg,_⟩
    · exact congrArg (h.opair h.emptySet) (T.unique _ _ oi oj _ _ hg hom)
    · exact (base g hg).elim
    · obtain rfl := eqstage (Model.ordinal_mem oi li) hg
      exact (h.mem_irrefl j (((h.ordinal_subset oi oj).2 ij) j li)).elim
  · have ji := (h.ordinal_trichotomy oi oj).resolve_left (fun e => ij (Or.inl e)) |>.resolve_left (fun e => ij (Or.inr e))
    let f := h.identity (h.first (T.obj j))
    have hf := graphInjection_id h (T.graph j oj)
    refine ⟨_,T.mem_presheaf.2 (Or.inr (Or.inr ⟨j,ji,f,hf,rfl⟩)),?_⟩
    intro z hz
    rcases T.mem_presheaf.1 hz with ⟨g,hg,_⟩ | ⟨g,hg,_⟩ | ⟨l,li,g,hg,rfl⟩
    · exact (T.no_up _ _ oi ji g hg).elim
    · exact (base g hg).elim
    · obtain rfl := eqstage (Model.ordinal_mem oi li) hg
      rw [T.unique _ _ oj oj g f ((mem_graphInjections h).1 hg).1 ((mem_graphInjections h).1 hf).1]

end ReverseGraphSystem
end
end Cotorsion.GBC
