import WvpCpc.GBC.KernelHistory

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

private theorem relationClass_exists (U E x : M) : ∃ A, ∀ y, r y A ↔ r y U ∧ r (h.opair x y) E := by
  let p : Elementary 0 3 := Elementary.entry 1 2 0
  obtain ⟨A,hA⟩ := h.separate p Fin.elim0 (fun i => Fin.elim0 i) ![E,x] U
  exact ⟨A,fun y => (hA y).trans (and_congr_right fun _ => ((Elementary.realize_entry _ _ _ _ _ _).trans h.graphEntry_iff))⟩

def relationClass (U E x : M) := (h.relationClass_exists U E x).choose

theorem mem_relationClass {U E x z : M} : r z (h.relationClass U E x) ↔ r z U ∧ r (h.opair x z) E := (h.relationClass_exists U E x).choose_spec z

theorem classMap_relationClass {U E x : M → M} (hU : h.ClassMap U) (hE : h.ClassMap E) (hx : h.ClassMap x) :
    h.ClassMap (fun z => h.relationClass (U z) (E z) (x z)) := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 3 := .ex 2 (.ex 3 (.ex 4 (AlgebraFormula.conjunction [
    .pred 0 (.pair (v 1) (v 2)),.pred 1 (.pair (v 1) (v 3)),.pred 2 (.pair (v 1) (v 4)),
    .all 5 (.iff (.mem (v 5) (v 0)) (.conj (.mem (v 5) (v 2)) (.mem (.pair (v 4) (v 5)) (v 3))))])))
  let K := ![h.classGraph U,h.classGraph E,h.classGraph x]
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula p K (fun i => by fin_cases i <;> first | exact hU | exact hE | exact hx) σ Fin.elim0
  intro s y
  have pairMem (g : M → M) (a b : M) : h.opair a b ∈ h.classGraph g ↔ b = g a := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [p,AlgebraFormula.conjunction,SetFormula.interpret,SetTerm.interpret,Function.update,v,σ,K,pairMem]
  exact ⟨fun e => h.extensional _ _ (fun t => (e t).trans h.mem_relationClass.symm),fun e => e ▸ fun _ => h.mem_relationClass⟩

private def classValueAt (p : M) := h.relationClass (h.first (h.first p)) (h.second (h.first p)) (h.second p)
private theorem classMap_classValueAt : h.ClassMap h.classValueAt := h.classMap_relationClass
  (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second

def quotientMap (U E : M) := h.table h.classValueAt h.classMap_classValueAt (h.opair U E) U

theorem classMap_quotientMap {U E : M → M} (hU : h.ClassMap U) (hE : h.ClassMap E) : h.ClassMap (fun s => h.quotientMap (U s) (E s)) :=
  ClassMap.table_params h h.classMap_classValueAt (hU.pair h hE) hU

theorem quotientMap_value {U E x : M} (hx : r x U) : h.value (h.quotientMap U E) x = h.relationClass U E x := by
  simp [quotientMap,h.table_val _ _ _ _ hx,classValueAt]

include h in
private theorem range_exists (s : M) : ∃ d, ∀ y, r y d ↔ ∃ x, GraphEntry r s x y := by
  let p : Elementary 0 2 := .ex (.entry (Fin.succ (Fin.succ 0)) 0 1)
  obtain ⟨d,hd⟩ := h.separate p Fin.elim0 (fun i => Fin.elim0 i) ![s] (h.unionSet (h.unionSet s))
  refine ⟨d,fun i => (hd i).trans ?_⟩
  simp only [p,Elementary.realize_ex,Elementary.realize_entry]
  change (_ ∧ ∃ x, GraphEntry r s x i) ↔ _
  refine ⟨And.right,fun ⟨x,hx⟩ => ⟨(h.mem_unionSet _ _).2 ?_,x,hx⟩⟩
  exact ⟨h.upair x i,(h.mem_unionSet _ _).2 ⟨h.opair x i,h.graphEntry_iff.1 hx,h.mem_upair.2 (Or.inr rfl)⟩,h.mem_upair.2 (Or.inr rfl)⟩

def range (f : M) := (h.range_exists f).choose
theorem mem_range {f y : M} : r y (h.range f) ↔ ∃ x, GraphEntry r f x y := (h.range_exists f).choose_spec y

theorem classMap_range : h.ClassMap h.range := by
  let p : Elementary 0 2 := .all ((Elementary.mem 0 1).iff (.ex (.entry (Fin.succ (Fin.succ (Fin.succ 0))) 0 1)))
  apply h.classMap_of_elementary p Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
  intro x y
  simp only [p,Elementary.realize,Elementary.realize_iff,Elementary.realize_ex,Elementary.realize_entry]
  change (∀ t, r t y ↔ ∃ a, GraphEntry r x a t) ↔ _
  exact ⟨fun he => h.extensional _ _ (fun _ => (he _).trans h.mem_range.symm),fun e => e ▸ fun _ => h.mem_range⟩

def quotient (U E : M) := h.range (h.quotientMap U E)
theorem mem_quotient {U E c : M} : r c (h.quotient U E) ↔ ∃ x, r x U ∧ c = h.relationClass U E x := by
  rw [quotient,h.mem_range]
  simp only [h.graphEntry_iff,quotientMap,h.mem_table]
  constructor
  · rintro ⟨x,y,hy,e⟩
    exact ⟨y,hy,by simpa [classValueAt] using (h.opair_inj e).2⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,x,hx,by simp [classValueAt]⟩

theorem quotientMap_function (U E : M) : IsFunction r U (h.quotient U E) (h.quotientMap U E) := by
  obtain ⟨_,ht,_⟩ := h.table_function h.classMap_classValueAt (h.opair U E) U
  apply h.IsFunction_of_values ht
  intro x hx
  exact h.mem_quotient.2 ⟨x,hx,h.quotientMap_value hx⟩

structure SetoidOn (U E : M) : Prop where
  refl : ∀ x, r x U → r (h.opair x x) E
  symm : ∀ x, r x U → ∀ y, r y U → r (h.opair x y) E → r (h.opair y x) E
  trans : ∀ x, r x U → ∀ y, r y U → ∀ z, r z U → r (h.opair x y) E → r (h.opair y z) E → r (h.opair x z) E

theorem relationClass_eq {U E x y : M} (s : h.SetoidOn U E) (hx : r x U) (hy : r y U) :
    h.relationClass U E x = h.relationClass U E y ↔ r (h.opair x y) E := by
  constructor
  · intro e
    have H : r y (h.relationClass U E x) := e ▸ h.mem_relationClass.2 ⟨hy,s.refl y hy⟩
    exact (h.mem_relationClass.1 H).2
  · intro e
    apply h.extensional
    intro z
    rw [h.mem_relationClass,h.mem_relationClass]
    exact and_congr_right fun hz => ⟨s.trans _ hy _ hx _ hz (s.symm _ hx _ hy e),s.trans _ hx _ hy _ hz e⟩

/-- A map constant on equivalence classes induces a unique internal map from the quotient. -/
theorem quotient_desc {U E V f : M} (s : h.SetoidOn U E) (hf : IsFunction r U V f)
    (respect : ∀ x, r x U → ∀ y, r y U → r (h.opair x y) E → h.value f x = h.value f y) :
    ∃! g, IsFunction r (h.quotient U E) V g ∧ ∀ x, r x U → h.value g (h.relationClass U E x) = h.value f x := by
  let Q (c y : M) := ∃ x, r x U ∧ h.value (h.quotientMap U E) x = c ∧ y = h.value f x
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .exIn 5 (v 2) (.conj (.eq (.app (v 3) (v 5)) (v 1)) (.eq (v 0) (.app (v 4) (v 5))))
  let σ : ℕ → Expr (Fin 5) := fun i => .var (match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 4)
  have hQ : {z | ∃ a y, z = h.opair a y ∧ Q a y} ∈ classes := by
    apply h.graph_of_formula p Fin.elim0 (fun i => Fin.elim0 i) σ ![U,h.quotientMap U E,f]
    intro a y
    rfl
  obtain ⟨g,hg,eg⟩ := h.map_of_relation (h.quotient U E) V hQ (fun c hc => by
    obtain ⟨x,hx,rfl⟩ := h.mem_quotient.1 hc
    refine ⟨h.value f x,⟨h.value_mem hf hx,x,hx,h.quotientMap_value hx,rfl⟩,?_⟩
    rintro _ ⟨_,y,hy,ec,rfl⟩
    exact respect _ hy _ hx ((h.relationClass_eq s hy hx).1 ((h.quotientMap_value hy).symm.trans ec)))
  have ev (x : M) (hx : r x U) : h.value g (h.relationClass U E x) = h.value f x := by
    obtain ⟨y,hy,ec,ey⟩ := eg _ (h.mem_quotient.2 ⟨x,hx,rfl⟩)
    exact ey.trans (respect _ hy _ hx ((h.relationClass_eq s hy hx).1 ((h.quotientMap_value hy).symm.trans ec)))
  refine ⟨g,⟨hg,ev⟩,fun t ht => h.function_ext ht.1 hg (fun a ha => ?_)⟩
  obtain ⟨x,hx,rfl⟩ := h.mem_quotient.1 ha
  exact (ht.2 _ hx).trans (ev x hx).symm

end
end Cotorsion.GBC.Model
