import WvpCpc.Tower.Reflection
import WvpCpc.Wilson.Strength
import Mathlib.Data.Fin.VecNotation

namespace Cotorsion.InverseSystem.Material
open Order Wilson
universe u

/-- A carrier of a module is coded by the order type of a well-order on its elements. -/
noncomputable def element {A : Type u} (x : A) : ZFSet.{u} :=
  ordinalSet (Ordinal.typein (@WellOrderingRel A) x)

noncomputable def carrier (A : Type u) : ZFSet.{u} :=
  ordinalSet (Ordinal.type (@WellOrderingRel A))

theorem element_injective {A : Type u} : Function.Injective (@element A) :=
  ordinalSet_injective.comp (Ordinal.typein (@WellOrderingRel A)).injective

theorem mem_carrier {A : Type u} {x : ZFSet.{u}} : x ∈ carrier A ↔ ∃ a : A, element a = x := by
  rw [carrier,mem_ordinalSet_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨a,rfl⟩ := Ordinal.typein_surj (@WellOrderingRel A) hi
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,Ordinal.typein_lt_type _ _,rfl⟩

noncomputable def graph {I : Type*} [Small.{u} I] (a b : I → ZFSet.{u}) :=
  ZFSet.range (fun i => ZFSet.pair (a i) (b i))

theorem graph_mem {I : Type*} [Small.{u} I] {a b : I → ZFSet.{u}} {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ graph a b ↔ ∃ i, a i = x ∧ b i = y := by
  simp only [graph,ZFSet.mem_range,Set.mem_range,ZFSet.pair_inj]

/-- The union of the values in the section of a binary relation g at x. -/
noncomputable def app (g x : ZFSet.{u}) :=
  ZFSet.sUnion ((ZFSet.sUnion (ZFSet.sUnion g)).sep (fun y => ZFSet.pair x y ∈ g))

theorem mem_app {g x z : ZFSet.{u}} : z ∈ app g x ↔ ∃ y, ZFSet.pair x y ∈ g ∧ z ∈ y := by
  simp only [app,ZFSet.mem_sUnion,ZFSet.mem_sep]
  constructor
  · exact fun ⟨y,⟨_,hy⟩,hz⟩ => ⟨y,hy,hz⟩
  · rintro ⟨y,hy,hz⟩
    exact ⟨y,⟨⟨{x,y},⟨ZFSet.pair x y,hy,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,ZFSet.mem_pair.mpr (Or.inr rfl)⟩,hy⟩,hz⟩

theorem app_graph {I : Type*} [Small.{u} I] {a b : I → ZFSet.{u}} (hinj : Function.Injective a) (i : I) :
    app (graph a b) (a i) = b i := by
  ext z
  rw [mem_app]
  constructor
  · rintro ⟨y,hy,hz⟩
    obtain ⟨j,hj,rfl⟩ := graph_mem.mp hy
    exact hinj hj ▸ hz
  · exact fun hz => ⟨_,graph_mem.mpr ⟨i,rfl,rfl⟩,hz⟩

/-- The graph of a function on a single module carrier. -/
noncomputable def unary {A B : Type u} (f : A → B) := graph element (element ∘ f)

@[simp] theorem app_unary {A B : Type u} (f : A → B) (x : A) :
    app (unary f) (element x) = element (f x) := app_graph element_injective x

/-- The curried graph of a binary operation. -/
noncomputable def binary {A B D : Type u} (f : A → B → D) := graph element (fun a => unary (f a))

@[simp] theorem app_binary {A B D : Type u} (f : A → B → D) (a : A) (b : B) :
    app (app (binary f) (element a)) (element b) = element (f a b) := by
  rw [binary,app_graph element_injective,app_unary]

variable {S : Type u} [Ring S] {A : Ordinal.{u} → Type u}
  [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)] (T : InverseSystem S A)

noncomputable def restrictions (β : Ordinal.{u}) : ZFSet.{u} :=
  graph (fun i : Set.Iic β => ordinalSet i.val) (fun i => unary (T.map i.2))

theorem app_restrictions {α β : Ordinal.{u}} (h : α ≤ β) (x : A β) :
    app (app (restrictions T β) (ordinalSet α)) (element x) = element (T.map h x) := by
  have he : app (restrictions T β) (ordinalSet α) = unary (T.map h) :=
    app_graph (a := fun i : Set.Iic β => ordinalSet i.val) (b := fun i => unary (T.map i.2))
      (ordinalSet_injective.comp Subtype.val_injective) ⟨α,h⟩
  rw [he,app_unary]

/-- A finite sequence of sets, coded as a graph on the finite ordinals. -/
noncomputable def record {n : ℕ} (f : Fin n → ZFSet.{u}) :=
  graph (fun i : Fin n => ordinalSet (i.val : Ordinal)) f

theorem app_record {n : ℕ} (f : Fin n → ZFSet.{u}) (i : Fin n) :
    app (record f) (ordinalSet (i.val : Ordinal)) = f i :=
  app_graph (b := f) (a := fun i : Fin n => ordinalSet (i.val : Ordinal.{u}))
    (fun _ _ h => Fin.ext (Nat.cast_injective (ordinalSet_injective h))) i

/-- The stage, its operations, the projections, and its scalar carrier. -/
noncomputable def stage (α : Ordinal.{u}) : ZFSet.{u} :=
  record ![carrier (A α), binary (· + · : A α → A α → A α), binary (· • · : S → A α → A α),
    restrictions T α, carrier S]

noncomputable def table (μ : Ordinal.{u}) : ZFSet.{u} :=
  graph (fun i : Set.Iic μ => ordinalSet i.val) (fun i => stage T i.val)

theorem app_table {μ i : Ordinal.{u}} (h : i ≤ μ) : app (table T μ) (ordinalSet i) = stage T i :=
  app_graph (a := fun i : Set.Iic μ => ordinalSet i.val) (b := fun i => stage T i.val)
    (ordinalSet_injective.comp Subtype.val_injective) ⟨i,h⟩

/-- The bounded tower is the graph of its stages paired with its ordinal domain. -/
noncomputable def boundedTower (μ : Ordinal.{u}) : ZFSet.{u} := record ![ordinalSet (succ μ), table T μ]

/-- The class coding the bounded towers. -/
def towerClass : Set ZFSet.{u} := Set.range (boundedTower T)

noncomputable abbrev field (a : ZFSet.{u}) (n : ℕ) := app a (ordinalSet n)

theorem field_domain (μ : Ordinal.{u}) : field (boundedTower T μ) 0 = ordinalSet (succ μ) :=
  app_record _ (0 : Fin 2)

theorem field_table (μ : Ordinal.{u}) : field (boundedTower T μ) 1 = table T μ :=
  app_record _ (1 : Fin 2)

theorem field_carrier (μ : Ordinal.{u}) : field (stage T μ) 0 = carrier (A μ) := app_record _ (0 : Fin 5)
theorem field_add (μ : Ordinal.{u}) : field (stage T μ) 1 = binary (· + · : A μ → A μ → A μ) := app_record _ (1 : Fin 5)
theorem field_smul (μ : Ordinal.{u}) : field (stage T μ) 2 = binary (· • · : S → A μ → A μ) := app_record _ (2 : Fin 5)
theorem field_restrict (μ : Ordinal.{u}) : field (stage T μ) 3 = restrictions T μ := app_record _ (3 : Fin 5)
theorem field_scalars (μ : Ordinal.{u}) : field (stage T μ) 4 = carrier S := app_record _ (4 : Fin 5)

end Cotorsion.InverseSystem.Material
