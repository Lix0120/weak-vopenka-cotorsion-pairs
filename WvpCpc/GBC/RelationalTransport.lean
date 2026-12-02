import WvpCpc.GBC.GenericReverseSystem

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} (L : RelationalLanguage N)
noncomputable section

def structuresOnSubsets (X : M) := h.product (h.powerSet X) (h.functions L.symbols (h.powerSet (N.words X)))

theorem structuresOnSubsets_class : h.ClassMap L.structuresOnSubsets :=
  h.classMap_product power_class (ModelOps.classMap_functions h (h.classMap_const _) (N.words_class.comp h power_class))

/-- Transport each relation along the injection on vertices. -/
theorem structure_on_subset {Y X f : M} (sY : L.Structure Y) (inj : Injection h (h.first Y) X f) :
    ∃ K, r K (L.structuresOnSubsets X) ∧ L.Structure K ∧ L.Hom Y K f ∧ ∃ g, L.Hom K Y g ∧
      (∀ x, r x (h.first Y) → h.value g (h.value f x)=x) ∧ ∀ y, r y (h.first K) → h.value f (h.value g y)=y := by
  let cf := (h.classMap_const f).apply h h.classMap_id
  let A := h.classImage cf (h.first Y)
  have bf {x : M} (mx : r x (h.first Y)) : r (h.value f x) A := (h.mem_classImage cf _ _).2 ⟨x,mx,rfl⟩
  have sub : SubsetOf r A X := by
    intro y my
    obtain ⟨x,mx,rfl⟩ := (h.mem_classImage cf _ _).1 my
    exact h.value_mem inj.func mx
  have ff : IsFunction r (h.first Y) A f := h.IsFunction_of_values inj.func (fun _ mx => bf mx)
  let push := h.classMap_compose h.classMap_id (h.classMap_const f)
  let row (s : M) := h.classImage push (relation (h:=h) Y s)
  have cr : h.ClassMap row := h.classMap_classImage push (relation_class (h.classMap_const Y) h.classMap_id)
  obtain ⟨_,R,fr,atR,_⟩ := cr.onSet h L.symbols
  let K := h.opair A R
  have rK {s t : M} (ms : r s L.symbols) : r t (relation (h:=h) K s) ↔ ∃ v, r v (relation (h:=h) Y s) ∧ h.compose v f=t := by
    change r t (h.value (h.second (h.opair A R)) s) ↔ _
    rw [h.second_pair,atR s ms]
    exact h.mem_classImage push _ _
  have tuples {s t : M} (ms : r s L.symbols) (mt : r t (relation (h:=h) K s)) : IsFunction r (h.value L.arity s) A t := by
    obtain ⟨v,mv,rfl⟩ := (rK ms).1 mt
    exact h.compose_function (sY.tuples s ms v mv) ff
  have table : IsFunction r L.symbols (h.powerSet (N.words A)) R := by
    apply h.IsFunction_of_values fr
    intro s ms
    apply (h.mem_powerSet _ _).2
    intro t mt
    exact N.mem_words.2 ⟨_,h.value_mem L.function ms,tuples ms (by simpa only [relation,K,h.second_pair] using mt)⟩
  have largertable : IsFunction r L.symbols (h.powerSet (N.words X)) R := Model.IsFunction_mono table (fun U mU =>
    (h.mem_powerSet _ _).2 (fun t mt => N.words_mono sub _ ((h.mem_powerSet _ _).1 mU _ mt)))
  have fk : L.Structure K := ⟨by simp [K],by simpa [K] using table,fun s ms t mt => by simpa [K] using tuples ms mt⟩
  have forward : L.Hom Y K f := ⟨by simpa [K] using ff,fun s ms t mt => (rK ms).2 ⟨t,mt,rfl⟩⟩
  obtain ⟨u,cu,back⟩ := ModelOps.partial_inverse h cf (h.first Y)
  obtain ⟨_,g,fg,ev,_⟩ := cu.onSet h A
  have inv {y : M} (my : r y A) : r (u y) (h.first Y) ∧ h.value f (u y)=y := back y ((h.mem_classImage cf _ _).1 my)
  have gf : IsFunction r A (h.first Y) g := h.IsFunction_of_values fg (fun _ my => (ev _ my).symm ▸ (inv my).1)
  have left (x : M) (mx : r x (h.first Y)) : h.value g (h.value f x)=x := by
    rw [ev _ (bf mx)]
    exact inj.inj _ (inv (bf mx)).1 x mx (inv (bf mx)).2
  have right (y : M) (my : r y A) : h.value f (h.value g y)=y := (congrArg (h.value f) (ev y my)).trans (inv my).2
  refine ⟨K,h.pair_mem_product.2 ⟨(h.mem_powerSet _ _).2 sub,h.mem_functions.2 largertable⟩,fk,forward,g,
    ⟨by simpa [K] using gf,?_⟩,left,by simpa [K] using right⟩
  intro s ms t mt
  obtain ⟨v,mv,rfl⟩ := (rK ms).1 mt
  have fv := sY.tuples s ms v mv
  have e : h.compose (h.compose v f) g=v := by
    apply h.function_ext (h.compose_function (h.compose_function fv ff) gf) fv
    intro i mi
    rw [h.compose_value (h.compose_function fv ff) mi,h.compose_value fv mi,left _ (h.value_mem fv mi)]
  rwa [e]

end
end Cotorsion.GBC.RelationalLanguage
