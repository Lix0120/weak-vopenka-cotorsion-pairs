import WvpCpc.GBC.ClassMaps

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

include h in
private theorem domain_exists (s : M) : ∃ d, ∀ i, r i d ↔ ∃ y, GraphEntry r s i y := by
  let p : Elementary 0 2 := .ex (.entry (Fin.succ (Fin.succ 0)) 1 0)
  obtain ⟨d,hd⟩ := h.separate p Fin.elim0 (fun i => Fin.elim0 i) ![s] (h.unionSet (h.unionSet s))
  refine ⟨d,fun i => (hd i).trans ?_⟩
  simp only [p,Elementary.realize_ex,Elementary.realize_entry]
  change (_ ∧ ∃ y, GraphEntry r s i y) ↔ _
  refine ⟨And.right,fun ⟨y,hy⟩ => ⟨(h.mem_unionSet _ _).2 ?_,y,hy⟩⟩
  exact ⟨h.upair i i,(h.mem_unionSet _ _).2 ⟨h.opair i y,h.graphEntry_iff.1 hy,h.mem_upair.2 (Or.inl rfl)⟩,h.mem_upair.2 (Or.inl rfl)⟩

def domain (s : M) := (h.domain_exists s).choose
theorem mem_domain {s x : M} : r x (h.domain s) ↔ ∃ y, GraphEntry r s x y := (h.domain_exists s).choose_spec x

theorem classMap_domain : h.ClassMap h.domain := by
  let p : Elementary 0 2 := .all ((Elementary.mem 0 1).iff (.ex (.entry (Fin.succ (Fin.succ (Fin.succ 0))) 1 0)))
  apply h.classMap_of_elementary p Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
  intro s d
  simp only [p,Elementary.realize,Elementary.realize_iff,Elementary.realize_ex,Elementary.realize_entry]
  change (∀ x, r x d ↔ ∃ y, GraphEntry r s x y) ↔ d = h.domain s
  exact ⟨fun H => h.extensional _ _ (fun _ => (H _).trans h.mem_domain.symm),fun e => e ▸ fun _ => h.mem_domain⟩

theorem domain_of_function {X Y f : M} (hf : IsFunction r X Y f) : h.domain f = X := by
  apply h.extensional
  intro i
  rw [h.mem_domain]
  constructor
  · rintro ⟨y,he⟩
    obtain ⟨x,z,hx,_,eq⟩ := hf.1 _ (h.graphEntry_iff.1 he)
    exact (h.opair_inj (h.ordered_iff.1 eq)).1 ▸ hx
  · exact fun hi => ⟨_,h.entry_value hf hi⟩

def IsTable (f : M → M) (s a t : M) := ∀ z, r z t ↔ ∃ i, r i a ∧ z = h.opair i (f (h.opair s i))

theorem ClassMap.table_exists {f : M → M} (hf : h.ClassMap f) (s a : M) : ∃! t, h.IsTable f s a t := by
  have H := ClassMap.comp h (ClassMap.pair h (h.classMap_const s) h.classMap_id) hf
  obtain ⟨b,t,ht,et,_⟩ := H.onSet h a
  change ∀ i, r i a → h.value t i = f (h.opair s i) at et
  have he : h.IsTable f s a t := by
    intro z
    constructor
    · intro hz
      obtain ⟨i,y,hi,_,e⟩ := ht.1 z hz
      have ev := (h.value_eq_of_entry ht hi ⟨z,hz,e⟩).symm.trans (et i hi)
      exact ⟨i,hi,(h.ordered_iff.1 e).trans (congrArg (h.opair i) ev)⟩
    · rintro ⟨i,hi,rfl⟩
      exact et i hi ▸ h.graphEntry_iff.1 (h.entry_value ht hi)
  exact ⟨t,he,fun t' H' => h.extensional _ _ (fun z => (H' z).trans (he z).symm)⟩

def table (f : M → M) (hf : h.ClassMap f) (s a : M) := (hf.table_exists h s a).choose

theorem mem_table {f : M → M} (hf : h.ClassMap f) (s a z : M) : r z (h.table f hf s a) ↔ ∃ i, r i a ∧ z = h.opair i (f (h.opair s i)) :=
  (hf.table_exists h s a).choose_spec.1 z

theorem table_function {f : M → M} (hf : h.ClassMap f) (s a : M) :
    ∃ b, IsFunction r a b (h.table f hf s a) ∧ ∀ i, r i a → h.value (h.table f hf s a) i = f (h.opair s i) := by
  have H := ClassMap.comp h (ClassMap.pair h (h.classMap_const s) h.classMap_id) hf
  obtain ⟨b,t,ht,et,_⟩ := H.onSet h a
  change ∀ i, r i a → h.value t i = f (h.opair s i) at et
  have he : h.table f hf s a = t := by
    apply h.extensional
    intro z
    rw [h.mem_table]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact et i hi ▸ h.graphEntry_iff.1 (h.entry_value ht hi)
    · intro hz
      obtain ⟨i,y,hi,_,e⟩ := ht.1 z hz
      exact ⟨i,hi,(h.ordered_iff.1 e).trans (congrArg (h.opair i) ((h.value_eq_of_entry ht hi ⟨z,hz,e⟩).symm.trans (et i hi)))⟩
  exact he ▸ ⟨b,ht,et⟩

theorem table_val {f : M → M} (hf : h.ClassMap f) (s a i : M) (hi : r i a) : h.value (h.table f hf s a) i = f (h.opair s i) :=
  (h.table_function hf s a).choose_spec.2 i hi

/-- A set table with class-definable entries and varying set domain is a class map of the parameter. -/
theorem ClassMap.table {f d : M → M} (hf : h.ClassMap f) (hd : h.ClassMap d) :
    h.ClassMap (fun s => h.table f hf s (d s)) := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 2 := .ex 2 ((SetFormula.pred 0 (.pair (v 1) (v 2))).conj (.all 3
    (.iff (.mem (v 3) (v 0)) (.exIn 4 (v 2) (.ex 5 ((SetFormula.pred 1 (.pair (.pair (v 1) (v 4)) (v 5))).conj
      (.eq (v 3) (.pair (v 4) (v 5)))))))))
  let K : Fin 2 → Set M := ![{z | ∃ x, z = h.opair x (d x)},{z | ∃ x, z = h.opair x (f x)}]
  let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  have gh := h.graph_of_formula p K (fun i => by fin_cases i <;> first | exact hd | exact hf) σ Fin.elim0
  apply h.classMap_iff.2
  apply gh
  intro s t
  have dG (x y : M) : h.opair x y ∈ K 0 ↔ y = d x := by
    constructor
    · rintro ⟨t,e⟩; obtain ⟨rfl,e'⟩ := h.opair_inj e; exact e'
    · exact fun e => ⟨x,by rw [e]⟩
  have fG (x y : M) : h.opair x y ∈ K 1 ↔ y = f x := by
    constructor
    · rintro ⟨t,e⟩; obtain ⟨rfl,e'⟩ := h.opair_inj e; exact e'
    · exact fun e => ⟨x,by rw [e]⟩
  simp [p,SetFormula.interpret,SetFormula.exIn,SetTerm.interpret,Function.update,v,σ,dG,fG]
  exact ⟨fun he => (hf.table_exists h s (d s)).choose_spec.2 _ he,fun e => e ▸ h.mem_table hf s (d s)⟩

end
end Cotorsion.GBC.Model
