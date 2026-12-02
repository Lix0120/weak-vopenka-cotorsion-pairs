import WvpCpc.GBC.CofinalSections
import WvpCpc.GBC.WilsonRelations

namespace Cotorsion.GBC
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A set of relation symbols and its arity function into the natural numbers of the model. -/
structure RelationalLanguage (N : NaturalNumbers h) where
  symbols : M
  arity : M
  function : IsFunction r symbols N.set arity

namespace RelationalLanguage
variable {N : NaturalNumbers h} (L : RelationalLanguage N)

def relation (X s : M) := h.value (h.second X) s

theorem relation_class {X s : M → M} (cx : h.ClassMap X) (cs : h.ClassMap s) :
    h.ClassMap (fun p => relation (h := h) (X p) (s p)) := (cx.comp h h.classMap_second).apply h cs

/-- Structures are ordered pairs of a set and a table of relations on that set. -/
structure Structure (X : M) : Prop where
  pair : X = h.opair (h.first X) (h.second X)
  table : IsFunction r L.symbols (h.powerSet (N.words (h.first X))) (h.second X)
  tuples : ∀ s, r s L.symbols → ∀ t, r t (relation (h := h) X s) → IsFunction r (h.value L.arity s) (h.first X) t

theorem structure_class {X : M → M} (cx : h.ClassMap X) : {p | L.Structure (X p)} ∈ classes := by
  let cA := cx.comp h h.classMap_first
  let cR := cx.comp h h.classMap_second
  have cp := cx.equalizer h (cA.pair h cR)
  have cr := cR.membership h (ModelOps.classMap_functions h (h.classMap_const L.symbols) ((cA.comp h N.words_class).comp h power_class))
  have ct : {p | ∀ s, r s L.symbols → ∀ t, r t (relation (h := h) (X p) s) →
      IsFunction r (h.value L.arity s) (h.first (X p)) t} ∈ classes := by
    apply h.all_mem_class (h.classMap_const _)
    apply h.all_mem_class (relation_class (h.classMap_first.comp h cx) h.classMap_second)
    let u := h.classMap_first.comp h h.classMap_first
    let s := h.classMap_first.comp h h.classMap_second
    simpa only [h.mem_functions] using h.classMap_second.membership h
      (ModelOps.classMap_functions h ((h.classMap_const L.arity).apply h s) (u.comp h cA))
  convert h.class_conj cp (h.class_conj cr ct) using 1
  ext p
  change L.Structure (X p) ↔ _ ∧ r _ (h.functions _ _) ∧ _
  rw [h.mem_functions]
  exact ⟨fun e => ⟨e.pair,e.table,e.tuples⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

structure Hom (X Y f : M) : Prop where
  func : IsFunction r (h.first X) (h.first Y) f
  preserve : ∀ s, r s L.symbols → ∀ t, r t (relation (h := h) X s) → r (h.compose t f) (relation (h := h) Y s)

theorem hom_class {X Y f : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) (cf : h.ClassMap f) :
    {p | L.Hom (X p) (Y p) (f p)} ∈ classes := by
  let funs := ModelOps.classMap_functions h (cx.comp h h.classMap_first) (cy.comp h h.classMap_first)
  have keep : {p | ∀ s, r s L.symbols → ∀ t, r t (relation (h := h) (X p) s) →
      r (h.compose t (f p)) (relation (h := h) (Y p) s)} ∈ classes := by
    apply h.all_mem_class (h.classMap_const L.symbols)
    apply h.all_mem_class (relation_class (h.classMap_first.comp h cx) h.classMap_second)
    let u := h.classMap_first.comp h h.classMap_first
    let s := h.classMap_first.comp h h.classMap_second
    exact (h.classMap_compose h.classMap_second (u.comp h cf)).membership h (relation_class (u.comp h cy) s)
  convert h.class_conj (cf.membership h funs) keep using 1
  ext p
  change L.Hom _ _ _ ↔ r _ (h.functions _ _) ∧ _
  rw [h.mem_functions]
  exact ⟨fun q => ⟨q.func,q.preserve⟩,fun ⟨q,e⟩ => ⟨q,e⟩⟩

namespace Hom
variable {L} {X Y Z f g : M}

theorem id (sx : L.Structure X) : L.Hom X X (h.identity (h.first X)) := by
  refine ⟨h.identity_function _,fun s ms t mt => ?_⟩
  have ft := sx.tuples s ms t mt
  have eq := h.function_ext (h.compose_function ft (h.identity_function _)) ft (fun i mi =>
    (h.compose_value ft mi).trans (h.identity_value (h.value_mem ft mi)))
  exact eq.symm ▸ mt

theorem comp (sx : L.Structure X) (F : L.Hom X Y f) (G : L.Hom Y Z g) : L.Hom X Z (h.compose f g) := by
  refine ⟨h.compose_function F.func G.func,fun s ms t mt => ?_⟩
  have ft := sx.tuples s ms t mt
  have eq : h.compose (h.compose t f) g = h.compose t (h.compose f g) := by
    apply h.function_ext (h.compose_function (h.compose_function ft F.func) G.func) (h.compose_function ft (h.compose_function F.func G.func))
    intro i mi
    rw [h.compose_value (h.compose_function ft F.func) mi,h.compose_value ft mi,h.compose_value ft mi,h.compose_value F.func (h.value_mem ft mi)]
  exact eq ▸ G.preserve s ms _ (F.preserve s ms t mt)

end Hom

/-- The induced structure on U has the same tuples with entries in U. -/
def induced (X U : M) := h.opair U (h.table
  (fun p => h.interSet (relation (h := h) X (h.second p)) (h.functions (h.value L.arity (h.second p)) (h.first p)))
  (h.classMap_interSet (relation_class (h.classMap_const X) h.classMap_second)
    (ModelOps.classMap_functions h ((h.classMap_const L.arity).apply h h.classMap_second) h.classMap_first)) U L.symbols)

@[simp] theorem induced_carrier (X U : M) : h.first (L.induced X U)=U := h.first_pair ..

theorem mem_induced {X U s t : M} (ms : r s L.symbols) : r t (relation (h := h) (L.induced X U) s) ↔
    r t (relation (h := h) X s) ∧ IsFunction r (h.value L.arity s) U t := by
  simp only [induced,relation,h.second_pair,h.table_val _ _ _ _ ms,h.first_pair,h.mem_interSet,h.mem_functions]

theorem induced_structure (X U : M) : L.Structure (L.induced X U) := by
  refine ⟨by simp [induced],?_,fun s ms t mt => (L.induced_carrier X U).symm ▸ ((L.mem_induced ms).1 mt).2⟩
  unfold induced
  rw [h.first_pair,h.second_pair]
  obtain ⟨_,ft,ev⟩ := h.table_function _ U L.symbols
  apply h.IsFunction_of_values ft
  intro s ms
  rw [ev s ms]
  apply (h.mem_powerSet _ _).2
  intro t mt
  apply N.mem_words.2
  refine ⟨_,h.value_mem L.function ms,?_⟩
  apply h.mem_functions.1
  simpa only [h.first_pair,h.second_pair] using (h.mem_interSet.1 mt).2

theorem hom_of_partial {X Y U f : M} (funct : IsFunction r U (h.first Y) f)
    (pres : ∀ s, r s L.symbols → ∀ t, r t (relation (h := h) X s) →
      IsFunction r (h.value L.arity s) U t → r (h.compose t f) (relation (h := h) Y s)) : L.Hom (L.induced X U) Y f :=
  ⟨(L.induced_carrier _ _).symm ▸ funct,fun s ms t mt => pres s ms t ((L.mem_induced ms).1 mt).1 ((L.mem_induced ms).1 mt).2⟩

end RelationalLanguage
end
end Cotorsion.GBC
