import WvpCpc.GBC.RelationalFunctors
import WvpCpc.GBC.GraphPresheaf

namespace Cotorsion.GBC.RelationalLanguage.Presheaf
open Wilson InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (F : L.Presheaf)
noncomputable section
open scoped Classical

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

variable (C : L.Category)

theorem act_mem {a x : M} (ha : r a C.carrier) (hx : r x (F.carrier C.objects)) :
    r (F.act a x) (F.carrier C.objects) := by
  have zero : r h.emptySet (F.carrier C.objects) := F.mem_carrier.2 (Or.inl rfl)
  rcases F.mem_carrier.1 hx with rfl | hx'
  · simpa only [act_zero] using zero
  rcases C.mem_carrier.1 ha with rfl | rfl | ⟨a,ma,rfl⟩
  · simpa only [zero_act] using zero
  · simpa only [act_one] using hx
  obtain ⟨Y,_,z,mz,rfl⟩ := F.mem_basis.1 hx'
  obtain ⟨X,mX,D,_,f,hf,rfl⟩ := C.mem_arrows.1 ma
  by_cases d : D=Y
  · subst Y
    simp only [act_arrow,source_tag,target_tag,arrow_tag,ite_true]
    exact F.mem_carrier.2 (Or.inr (F.mem_basis.2 ⟨X,mX,_,F.mem (C.valid X mX) hf mz,rfl⟩))
  · simpa only [act_arrow,target_tag,if_neg d] using zero

theorem mul_act {a b x : M} (ha : r a C.carrier) (hb : r b C.carrier) (hx : r x (F.carrier C.objects)) :
    F.act (Basis.mul h a b) x = F.act b (F.act a x) := by
  rcases F.mem_carrier.1 hx with rfl | hx'
  · simp
  rcases C.mem_carrier.1 ha with rfl | rfl | ⟨g,hg,rfl⟩ <;> try simp
  rcases C.mem_carrier.1 hb with rfl | rfl | ⟨f,hf,rfl⟩ <;> try simp
  obtain ⟨X,_,z,mz,rfl⟩ := F.mem_basis.1 hx'
  obtain ⟨A,_,B,_,i,mi,rfl⟩ := C.mem_arrows.1 hf
  obtain ⟨D,_,E,_,j,mj,rfl⟩ := C.mem_arrows.1 hg
  by_cases bd : B=D <;> by_cases ex : E=X <;>
    simp only [Basis.mul_arrows,source_tag,target_tag,bd,ex,ite_true,ite_false,zero_act,act_arrow,act_zero,BoundedGraph.comp,arrow_tag]
  subst D
  subst X
  exact congrArg (h.opair A) (F.comp mi mj mz).symm

def pointed : PointedRightAction C.monoid where
  carrier := F.carrier C.objects
  basis := F.basis C.objects
  zero := h.emptySet
  act := F.act
  act_class := F.act_class
  nonzero _ := F.nonzero
  zero_mem := F.mem_carrier.2 (Or.inl rfl)
  closed := F.act_mem C
  zero_act x _ := F.zero_act x
  act_zero a _ := F.act_zero a
  one_act x _ := F.act_one x
  mul_act := F.mul_act C

def linearization := ((F.pointed C).exists_extension (TwoElementRing.coefficients N)).some

theorem rightModule : RightModule h C.algebra.fields (F.linearization C).fields :=
  (F.linearization C).module _

end
end Cotorsion.GBC.RelationalLanguage.Presheaf
