import WvpCpc.GBC.Axioms

namespace Cotorsion.GBC
open Set
universe u
noncomputable section

abbrev MaterialMem (x y : ZFSet.{u}) : Prop := x ∈ y

@[simp] theorem pairSet_material (x y t : ZFSet.{u}) : PairSet MaterialMem x y t ↔ t = {x,y} := by
  constructor
  · intro h
    exact ZFSet.ext (fun a => (h a).trans ZFSet.mem_pair.symm)
  · rintro rfl
    exact fun _ => ZFSet.mem_pair

@[simp] theorem orderedPair_material (x y t : ZFSet.{u}) : OrderedPair MaterialMem x y t ↔ t = ZFSet.pair x y := by
  simp only [OrderedPair,pairSet_material]
  constructor
  · rintro ⟨_,_,rfl,rfl,rfl⟩
    simp [ZFSet.pair]
  · intro h
    exact ⟨_,_,rfl,rfl,by simpa [ZFSet.pair] using h⟩

@[simp] theorem rel_material (G : Set ZFSet.{u}) (x y : ZFSet.{u}) :
    Rel MaterialMem G x y ↔ ZFSet.pair x y ∈ G := by
  simp [Rel]

/-- Replacement for every class relation functional on x. -/
theorem material_replacement (G : Set ZFSet.{u}) (x : ZFSet.{u})
    (h : ∀ z ∈ x, ∃! y, ZFSet.pair z y ∈ G) :
    ∃ s : ZFSet.{u}, ∀ y, y ∈ s ↔ ∃ z ∈ x, ZFSet.pair z y ∈ G := by
  let f (z : x.toSet) := (h z.val z.prop).choose
  refine ⟨ZFSet.range f,fun y => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.prop,(h z.val z.prop).choose_spec.1⟩
  · rintro ⟨z,hz,hy⟩
    exact ⟨⟨z,hz⟩,((h z hz).choose_spec.2 y hy).symm⟩

def choiceValue (x : ZFSet.{u}) : ZFSet.{u} := by
  classical exact if h : ∃ y, y ∈ x then h.choose else ∅

def choiceGraph : Set ZFSet.{u} := {z | ∃ x, z = ZFSet.pair x (choiceValue x)}

theorem choiceGraph_isChoice : IsChoice MaterialMem choiceGraph.{u} := by
  intro x h
  refine ⟨choiceValue x,?_,(rel_material _ _ _).2 ⟨x,rfl⟩,?_⟩
  · simpa [choiceValue,h] using h.choose_spec
  · intro z hz
    obtain ⟨t,ht⟩ := (rel_material _ _ _).1 hz
    obtain ⟨rfl,eq⟩ := ZFSet.pair_inj.1 ht
    exact eq

theorem material_model {classes : Set (Set ZFSet.{u})}
    (hc : ∀ {k n} (p : Elementary k (n+1)) (K : Fin k → Set ZFSet.{u}),
      (∀ i, K i ∈ classes) → ∀ v : Fin n → ZFSet.{u}, p.classOf MaterialMem K v ∈ classes)
    (hg : ∃ G ∈ classes, IsChoice MaterialMem G) : Model MaterialMem classes where
  extensional x y := ZFSet.ext
  empty := ⟨∅,fun _ => ZFSet.not_mem_empty _⟩
  pairing x y := ⟨{x,y},(pairSet_material x y _).2 rfl⟩
  union x := ⟨ZFSet.sUnion x,fun _ => ZFSet.mem_sUnion⟩
  powerset x := ⟨x.powerset,fun _ => ZFSet.mem_powerset⟩
  infinity := ⟨ZFSet.omega,∅,fun _ => ZFSet.not_mem_empty _,ZFSet.omega_zero,
    fun x hx => ⟨insert x x,ZFSet.omega_succ hx,fun _ => ZFSet.mem_insert_iff⟩⟩
  foundation x h := by
    obtain ⟨z,hz⟩ := h
    obtain ⟨y,hy,he⟩ := ZFSet.regularity x (fun e => ZFSet.not_mem_empty z (e ▸ hz))
    exact ⟨y,hy,fun z hzy hzx => ZFSet.not_mem_empty z (he ▸ ZFSet.mem_inter.2 ⟨hzx,hzy⟩)⟩
  comprehension := hc
  separation A _ x := ⟨x.sep A,fun _ => ZFSet.mem_sep⟩
  replacement G _ x h := by
    have he := material_replacement G x (fun z hz => by simpa only [rel_material] using h z hz)
    simpa only [rel_material,MaterialMem] using he
  globalChoice := hg

theorem full_model : Model MaterialMem (Set.univ : Set (Set ZFSet.{u})) :=
  material_model (fun _ _ _ _ => trivial) ⟨choiceGraph,trivial,choiceGraph_isChoice⟩

def generatedClasses (A : Set (Set ZFSet.{u})) : Set (Set ZFSet.{u}) :=
  {X | Generated MaterialMem (insert choiceGraph A) X}

theorem generated_model (A : Set (Set ZFSet.{u})) : Model MaterialMem (generatedClasses A) :=
  material_model (fun p K hK v => Generated.comprehension p K hK v)
    ⟨choiceGraph,Generated.param (mem_insert _ _),choiceGraph_isChoice⟩

theorem parameters_in_generated (A : Set (Set ZFSet.{u})) : A ⊆ generatedClasses A :=
  fun _ h => Generated.param (mem_insert_of_mem _ h)

theorem generated_le_model {A classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes)
    (hA : A ⊆ classes) (choice_mem : choiceGraph ∈ classes) : generatedClasses A ⊆ classes :=
  fun X hX => generated_le (insert_subset choice_mem hA) h.comprehension X hX

end
end Cotorsion.GBC
