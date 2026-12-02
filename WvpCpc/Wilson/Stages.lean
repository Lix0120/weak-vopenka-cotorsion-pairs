import WvpCpc.Wilson.PStructure
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.CategoryTheory.Category.Preorder

namespace Cotorsion.Wilson
open CategoryTheory Opposite
universe u

/-- The cumulative hierarchy inside ZFSet.{u}. -/
noncomputable def V (α : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sUnion (ZFSet.range fun i : Set.Iio α => (V i.val).powerset)
termination_by α
decreasing_by exact i.2

theorem mem_V (α : Ordinal.{u}) (x : ZFSet.{u}) : x ∈ V α ↔ x.rank < α := by
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rw [V,ZFSet.mem_sUnion]
    constructor
    · rintro ⟨s,hs,hx⟩
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hs
      have h := ZFSet.mem_powerset.mp hx
      exact lt_of_le_of_lt (ZFSet.rank_le_iff.mpr (fun _ hy => (ih i.val i.2 _).mp (h hy))) i.2
    · intro h
      refine ⟨(V x.rank).powerset,ZFSet.mem_range.mpr ⟨⟨x.rank,h⟩,rfl⟩,ZFSet.mem_powerset.mpr ?_⟩
      intro y hy
      exact (ih x.rank h y).mpr (ZFSet.rank_lt_of_mem hy)

theorem V_mono : Monotone (fun α : Ordinal.{u} => (V α).toSet) := by
  intro α β h x hx
  exact (mem_V β x).mpr (((mem_V α x).mp hx).trans_le h)

theorem V_transitive (α : Ordinal.{u}) : (V α).IsTransitive := by
  intro x hx y hy
  exact (mem_V _ _).mpr ((ZFSet.rank_lt_of_mem hy).trans ((mem_V _ _).mp hx))

noncomputable abbrev carrier (α : Ordinal.{u}) := Shrink.{u} (V α).toSet

noncomputable def material (α : Ordinal.{u}) : carrier α ↪ ZFSet.{u} :=
  (equivShrink (V α).toSet).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem material_mem (α : Ordinal.{u}) (x : carrier α) : material α x ∈ V α := ((equivShrink _).symm x).2

theorem exists_material {α : Ordinal.{u}} {x : ZFSet.{u}} (hx : x ∈ V α) : ∃ v : carrier α, material α v = x :=
  ⟨equivShrink _ ⟨x,hx⟩,congrArg Subtype.val ((equivShrink _).symm_apply_apply _)⟩

noncomputable def stage (C : Set ZFSet.{u}) (α : Ordinal.{u}) : PStructure.{u} where
  X := carrier α
  E x y := material α x ∈ material α y
  point := material α ⁻¹' C

private noncomputable def includeStage {α β : Ordinal.{u}} (h : α ≤ β) (x : carrier α) : carrier β :=
  equivShrink _ ⟨material α x,V_mono h (material_mem _ _)⟩

@[simp] private theorem material_include {α β : Ordinal.{u}} (h : α ≤ β) (x : carrier α) :
    material β (includeStage h x) = material α x := congrArg Subtype.val ((equivShrink _).symm_apply_apply _)

/-- The trivial backward morphism between the pointed structures on Vα and Vβ. -/
noncomputable def stageRestriction (C : Set ZFSet.{u}) {α β : Ordinal.{u}} (h : α ≤ β) :
    Hom (stage C β) (stage C α) :=
  restrict (includeStage h) (fun {x y} hxy => by
    change material β (includeStage h x) ∈ material β (includeStage h y)
    simpa using hxy) (fun y z hz => by
      change material β z ∈ material β (includeStage h y) at hz
      rw [material_include] at hz
      obtain ⟨x,hx⟩ := exists_material (V_transitive α _ (material_mem α y) hz)
      refine ⟨x,?_,(material β).injective ?_⟩
      · change material α x ∈ material α y
        rwa [hx]
      · rw [material_include,hx]) (fun x => by
        change material β (includeStage h x) ∈ C ↔ material α x ∈ C
        rw [material_include])

/-- Wilson's ordinal diagram of pointed P-structures. -/
noncomputable def stageFunctor (C : Set ZFSet.{u}) : (Ordinal.{u})ᵒᵖ ⥤ PStructure.{u} where
  obj i := stage C i.unop
  map f := stageRestriction C (le_of_op_hom f)
  map_id i := by
    apply Hom.ext
    funext A
    ext s
    change mapWord (includeStage (show i.unop ≤ i.unop from le_refl _)) s ∈ A ↔ s ∈ A
    have e : mapWord (includeStage (show i.unop ≤ i.unop from le_refl _)) s = s := by
      obtain ⟨n,s⟩ := s
      apply congrArg (Sigma.mk n)
      exact funext fun j => (material _).injective (material_include _ _)
    rw [e]
  map_comp {i j k} f g := by
    apply Hom.ext
    funext A
    ext s
    change mapWord _ s ∈ A ↔ mapWord _ (mapWord _ s) ∈ A
    apply iff_of_eq
    apply congrArg (fun t => t ∈ A)
    obtain ⟨m,a⟩ := s
    apply congrArg (Sigma.mk m)
    exact funext fun q => (material _).injective (by simp [mapWord,Function.comp_def])

end Cotorsion.Wilson
