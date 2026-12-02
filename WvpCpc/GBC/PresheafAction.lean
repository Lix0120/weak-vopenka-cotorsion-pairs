import WvpCpc.GBC.GraphPresheafMaps
import WvpCpc.GBC.InjectiveGraphCategory

namespace Cotorsion.GBC.BoundedGraph
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

/-- A contravariant functor on graphs and injective graph homomorphisms, with set values in the model. -/
structure Presheaf (h : Model r classes) where
  obj : M → M
  obj_class : h.ClassMap obj
  pull : M → M → M
  pull_class : h.ClassMap (fun p => pull (h.first p) (h.second p))
  mem : ∀ {C D a z}, IsGraph r C → IsGraph r D → r a (graphInjections h C D) → r z (obj D) → r (pull a z) (obj C)
  id : ∀ {C z}, IsGraph r C → r z (obj C) → pull (h.identity (h.first C)) z = z
  comp : ∀ {B C D a b z}, r a (graphInjections h B C) → r b (graphInjections h C D) →
    r z (obj D) → pull a (pull b z) = pull (h.compose a b) z

namespace Presheaf

def stage (T : ReverseGraphSystem h) (X : M) {i : M} (oi : OrdinalIn r i) : Presheaf h where
  obj := T.presheaf X i
  obj_class := T.presheaf_class X (h.classMap_const i) h.classMap_id
  pull := ReverseGraphSystem.restrictElement h
  pull_class := ReverseGraphSystem.restrictElement_class h h.classMap_first h.classMap_second
  mem gc _ a z := T.restrictElement_mem oi gc a z
  id _ z := T.restrictElement_id z
  comp a b z := T.restrictElement_comp ((mem_graphInjections h).1 a).2.func ((mem_graphInjections h).1 b).2.func z

def injections (H : M) (gH : IsGraph r H) : Presheaf h where
  obj C := graphInjections h C H
  obj_class := classMap_graphInjections h h.classMap_id (h.classMap_const H)
  pull := h.compose
  pull_class := h.classMap_compose h.classMap_first h.classMap_second
  mem gc _ a z := graphInjection_comp h gc gH a z
  id gc z := by
    have F := ((mem_graphInjections h).1 z).2.func
    apply h.function_ext (h.compose_function (h.identity_function _) F) F
    intro x hx
    rw [h.compose_value (h.identity_function _) hx,h.identity_value hx]
  comp a b z := by
    have A := ((mem_graphInjections h).1 a).2.func
    have B := ((mem_graphInjections h).1 b).2.func
    have Z := ((mem_graphInjections h).1 z).2.func
    apply h.function_ext (h.compose_function A (h.compose_function B Z)) (h.compose_function (h.compose_function A B) Z)
    intro x hx
    rw [h.compose_value A hx,h.compose_value B (h.value_mem A hx),h.compose_value (h.compose_function A B) hx,h.compose_value A hx]

def terminal (h : Model r classes) : Presheaf h where
  obj _ := h.upair h.emptySet h.emptySet
  obj_class := h.classMap_const _
  pull _ z := z
  pull_class := h.classMap_second
  mem _ _ _ z := z
  id _ _ := rfl
  comp _ _ _ := rfl

variable (F : Presheaf h)

private def fiber (C : M) := h.imageWith h.classMap_id C (F.obj C)
private theorem fiber_class : h.ClassMap F.fiber := h.classMap_imageWith h.classMap_id h.classMap_id F.obj_class

/-- The generators δ_z indexed by all objects and all sections z. -/
def basis (S : M) := h.unionSet (h.classImage F.fiber_class S)

theorem mem_basis {S x : M} : r x (F.basis S) ↔ ∃ C, r C S ∧ ∃ z, r z (F.obj C) ∧ h.opair C z = x := by
  rw [basis,h.mem_unionSet]
  constructor
  · rintro ⟨t,ht,m⟩
    obtain ⟨C,c,rfl⟩ := (h.mem_classImage _ _ _).1 ht
    exact ⟨C,c,(h.mem_imageWith _).1 m⟩
  · rintro ⟨C,c,z,hz,rfl⟩
    exact ⟨_,(h.mem_classImage _ _ _).2 ⟨C,c,rfl⟩,(h.mem_imageWith h.classMap_id).2 ⟨z,hz,rfl⟩⟩

private theorem pair_ne_zero (C z : M) : h.opair C z ≠ h.emptySet := by
  intro e
  apply h.not_mem_empty (h.upair C C)
  rw [←e]
  exact h.mem_upair.2 (Or.inl rfl)

def carrier (S : M) := h.unionPair (h.upair h.emptySet h.emptySet) (F.basis S)

theorem mem_carrier {S x : M} : r x (F.carrier S) ↔ x = h.emptySet ∨ r x (F.basis S) := by
  simp only [carrier,h.mem_unionPair,h.mem_upair,or_self]

theorem nonzero {S x : M} : r x (F.basis S) ↔ r x (F.carrier S) ∧ x ≠ h.emptySet := by
  rw [F.mem_carrier]
  constructor
  · intro m
    obtain ⟨C,_,z,_,rfl⟩ := F.mem_basis.1 m
    exact ⟨Or.inr m,pair_ne_zero _ _⟩
  · exact fun ⟨m,ne⟩ => m.resolve_left ne

def act (a x : M) := if a = Basis.one h then x else if a = Basis.zero h then h.emptySet
  else if x = h.emptySet then h.emptySet
  else if target h (h.second a) = h.first x then
    h.opair (source h (h.second a)) (F.pull (arrow h (h.second a)) (h.second x))
  else h.emptySet

theorem act_class : h.ClassMap (fun p => F.act (h.first p) (h.second p)) := by
  let a := h.classMap_first
  let x := h.classMap_second
  let f := a.comp h h.classMap_second
  let c0 := h.classMap_const h.emptySet
  let src := f.comp h h.classMap_first
  let tgt := (f.comp h h.classMap_second).comp h h.classMap_first
  let arr := (f.comp h h.classMap_second).comp h h.classMap_second
  have pull := ((arr.pair h (x.comp h h.classMap_second)).comp h F.pull_class)
  apply Model.ClassMap.ite h (a.equalizer h (h.classMap_const _)) x
  apply Model.ClassMap.ite h (a.equalizer h (h.classMap_const _)) c0
  apply Model.ClassMap.ite h (x.equalizer h c0) c0
  exact Model.ClassMap.ite h (tgt.equalizer h (x.comp h h.classMap_first))
    (src.pair h (by simpa only [Function.comp_def,h.first_pair,h.second_pair] using pull)) c0

@[simp] theorem act_one (x : M) : F.act (Basis.one h) x = x := by simp [act]
@[simp] theorem zero_act (x : M) : F.act (Basis.zero h) x = h.emptySet := by simp [act,Ne.symm (Basis.one_ne_zero h)]
@[simp] theorem act_zero (a : M) : F.act a h.emptySet = h.emptySet := by
  by_cases e : a = Basis.one h <;> by_cases d : a = Basis.zero h <;> simp [act,e,d]

theorem act_arrow (a C z : M) : F.act (Basis.ofArrow h a) (h.opair C z) =
    if target h a = C then h.opair (source h a) (F.pull (arrow h a) z) else h.emptySet := by
  simp only [act,Basis.ofArrow_ne_one,Basis.ofArrow_ne_zero,pair_ne_zero,ite_false]
  simp only [Basis.ofArrow,h.first_pair,h.second_pair]

theorem act_mem {I S a x : M} (ha : r a (injectiveCarrier h I S)) (hx : r x (F.carrier S)) : r (F.act a x) (F.carrier S) := by
  have zero : r h.emptySet (F.carrier S) := F.mem_carrier.2 (Or.inl rfl)
  rcases F.mem_carrier.1 hx with rfl | hx'
  · simpa only [act_zero] using zero
  rcases (mem_injectiveCarrier h).1 ha with rfl | ha'
  · simpa only [zero_act] using zero
  rcases (mem_injectiveBasis h).1 ha' with rfl | ⟨a,am,rfl⟩
  · simpa only [act_one] using hx
  obtain ⟨C,c,z,hz,rfl⟩ := F.mem_basis.1 hx'
  rw [act_arrow]
  split_ifs with e
  · obtain ⟨m,src,_,inj⟩ := (mem_injectiveArrows h).1 am
    obtain ⟨U,hU,V,hV,f,_,rfl⟩ := (mem_arrows h).1 m
    simp only [source_tag,target_tag,arrow_tag] at e src inj ⊢
    subst C
    exact F.mem_carrier.2 (Or.inr (F.mem_basis.2 ⟨U,src,_,F.mem ((mem_objects h).1 hU).2 ((mem_objects h).1 hV).2 inj hz,rfl⟩))
  · exact zero

theorem mul_act {I S a b x : M} (ha : r a (injectiveCarrier h I S)) (hb : r b (injectiveCarrier h I S))
    (hx : r x (F.carrier S)) : F.act (Basis.mul h a b) x = F.act b (F.act a x) := by
  rcases F.mem_carrier.1 hx with rfl | hx'
  · simp
  rcases (mem_injectiveCarrier h).1 ha with rfl | ha'
  · simp
  rcases (mem_injectiveBasis h).1 ha' with rfl | ⟨g,hg,rfl⟩
  · simp
  rcases (mem_injectiveCarrier h).1 hb with rfl | hb'
  · simp
  rcases (mem_injectiveBasis h).1 hb' with rfl | ⟨f,hf,rfl⟩
  · simp
  obtain ⟨C,_,z,hz,rfl⟩ := F.mem_basis.1 hx'
  have fi := ((mem_injectiveArrows h).1 hf).2.2.2
  have gi := ((mem_injectiveArrows h).1 hg).2.2.2
  by_cases fg : target h f = source h g <;> by_cases gc : target h g = C <;>
    simp only [Basis.mul_arrows,fg,gc,ite_false,ite_true,zero_act,act_arrow,act_zero,BoundedGraph.comp,source_tag,target_tag,arrow_tag]
  subst C
  rw [←fg] at gi
  exact congrArg (h.opair (source h f)) (F.comp fi gi hz).symm

/-- The action of the arrows into the complete graph on its generator gives every
generator of the constant functor in §2. -/
theorem terminal_generated {I S : M} (sub : SubsetOf r S (objects h I)) (base : r (completeGraph h I) S)
    {x : M} (hx : r x ((terminal h).basis S)) :
    ∃ a, r a (injectiveBasis h I S) ∧
      (terminal h).act a (h.opair (completeGraph h I) h.emptySet) = x := by
  obtain ⟨C,hC,z,hz,rfl⟩ := (terminal h).mem_basis.1 hx
  have eq : z = h.emptySet := (h.mem_upair.1 hz).elim (fun d => d) (fun d => d)
  subst z
  let f := h.identity (h.first C)
  let B := completeGraph h I
  let a := tag h C B f
  have mono := graphInjection_completeGraph h ((mem_objects h).1 (sub _ hC)).2 (vertices h (sub _ hC))
  have m : r a (injectiveArrows h I S) := (mem_injectiveArrows h).2
    ⟨(tag_mem h).2 ⟨sub _ hC,sub _ base,((mem_graphInjections h).1 mono).1⟩,by simpa [a] using hC,by simpa [a,B] using base,by
      simpa only [a,source_tag,target_tag,arrow_tag] using mono⟩
  exact ⟨_,(mem_injectiveBasis h).2 (Or.inr ⟨a,m,rfl⟩),by simp [act_arrow,a,B,terminal]⟩

/-- The summand of injections into the complete graph gives surjectivity of ε on
the generators in §2. -/
theorem stage_nonempty (T : ReverseGraphSystem h) (I : M) {i C : M} (oi : OrdinalIn r i)
    (cI : r C (objects h I)) : ∃ z, r z ((stage T I oi).obj C) := by
  have mono := graphInjection_completeGraph h ((mem_objects h).1 cI).2 (vertices h cI)
  exact ⟨_,T.mem_presheaf.2 (Or.inr (Or.inl ⟨_,mono,rfl⟩))⟩

end Presheaf
end
end Cotorsion.GBC.BoundedGraph
