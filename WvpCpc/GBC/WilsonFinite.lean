import WvpCpc.GBC.WilsonMarkers
import WvpCpc.GBC.QuotientSets

namespace Cotorsion.GBC.Model
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

def natOrdinal : ℕ → M
  | 0 => h.emptySet
  | n+1 => h.successor (natOrdinal n)

theorem natOrdinal_ordinal (n : ℕ) : OrdinalIn r (h.natOrdinal n) := by
  induction n with
  | zero => exact h.empty_ordinal
  | succ n ih => exact h.successor_ordinal ih

theorem natOrdinal_mem {i j : ℕ} (e : i < j) : r (h.natOrdinal i) (h.natOrdinal j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    apply (h.mem_successor _ _).2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e) with l | eq
    · exact Or.inr (ih l)
    · exact Or.inl (congrArg h.natOrdinal eq)

theorem natOrdinal_injective : Function.Injective h.natOrdinal := by
  intro i j eq
  rcases lt_trichotomy i j with ij | same | ji
  · exact (h.mem_irrefl _ (eq ▸ h.natOrdinal_mem ij)).elim
  · exact same
  · exact (h.mem_irrefl _ (eq ▸ h.natOrdinal_mem ji)).elim

/-- The set image of a fixed class function. -/
def classImage {f : M → M} (hf : h.ClassMap f) (a : M) :=
  h.range (h.table (fun p => f (h.second p)) (h.classMap_second.comp h hf) h.emptySet a)

theorem mem_classImage {f : M → M} (hf : h.ClassMap f) (a y : M) :
    r y (h.classImage hf a) ↔ ∃ x, r x a ∧ f x = y := by
  rw [classImage,h.mem_range]
  constructor
  · rintro ⟨x,he⟩
    obtain ⟨i,hi,e⟩ := (h.mem_table _ _ _ _).1 (h.graphEntry_iff.1 he)
    obtain ⟨rfl,fy⟩ := h.opair_inj e
    exact ⟨x,hi,by simpa using fy.symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,h.graphEntry_iff.2 ((h.mem_table _ _ _ _).2 ⟨x,hx,by simp⟩)⟩

theorem classMap_classImage {f a : M → M} (hf : h.ClassMap f) (ha : h.ClassMap a) :
    h.ClassMap (fun x => h.classImage hf (a x)) :=
  (ClassMap.table_params h (h.classMap_second.comp h hf) (h.classMap_const h.emptySet) ha).comp h h.classMap_range

theorem classMap_unionPair {a b : M → M} (ha : h.ClassMap a) (hb : h.ClassMap b) :
    h.ClassMap (fun x => h.unionPair (a x) (b x)) := by
  let v := InverseSystem.Material.Expr.var (A := ℕ)
  let p : SetFormula 2 := .ex 2 (.ex 3 (.conj (.pred 0 (.pair (v 1) (v 2))) (.conj (.pred 1 (.pair (v 1) (v 3)))
    (.all 4 (.iff (.mem (v 4) (v 0)) (.disj (.mem (v 4) (v 2)) (.mem (v 4) (v 3))))))))
  let σ : ℕ → InverseSystem.Material.Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
  apply h.classMap_iff.2
  apply h.graph_of_formula p ![h.classGraph a,h.classGraph b] (fun i => by fin_cases i <;> first | exact ha | exact hb) σ Fin.elim0
  intro x y
  have pair (f : M → M) (z t : M) : h.opair z t ∈ h.classGraph f ↔ t = f z := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [p,v,σ,SetFormula.interpret,SetTerm.interpret,Function.update,pair]
  exact ⟨fun e => h.extensional _ _ (fun z => (e z).trans h.mem_unionPair.symm),
    fun e => e ▸ fun _ => h.mem_unionPair⟩

def finiteUnion : {n : ℕ} → (Fin n → M) → M
  | 0, _ => h.emptySet
  | _+1, f => h.unionPair (f 0) (finiteUnion (Fin.tail f))

theorem mem_finiteUnion {n : ℕ} (f : Fin n → M) (x : M) : r x (h.finiteUnion f) ↔ ∃ i, r x (f i) := by
  induction n with
  | zero => exact ⟨fun e => (h.not_mem_empty x e).elim,fun ⟨i,_⟩ => i.elim0⟩
  | succ n ih =>
    rw [finiteUnion,h.mem_unionPair,ih]
    exact ⟨fun H => H.elim (fun e => ⟨0,e⟩) (fun ⟨i,e⟩ => ⟨i.succ,e⟩),
      fun ⟨i,e⟩ => Fin.cases Or.inl (fun j ej => Or.inr ⟨j,ej⟩) i e⟩

theorem classMap_finiteUnion {n : ℕ} {a : Fin n → M → M} (ha : ∀ i, h.ClassMap (a i)) :
    h.ClassMap (fun x => h.finiteUnion (fun i => a i x)) := by
  induction n with
  | zero => exact h.classMap_const h.emptySet
  | succ n ih =>
    exact h.classMap_unionPair (ha 0) (ih (a := fun i => a i.succ) (fun i => ha i.succ))

end
end Cotorsion.GBC.Model
