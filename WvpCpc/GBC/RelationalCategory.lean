import WvpCpc.GBC.RelationalCharts
import WvpCpc.GBC.TwoElementCategoryAlgebra

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InverseSystem.Material InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} (L : RelationalLanguage N)
noncomputable section

structure InjHom (X Y f : M) extends L.Hom X Y f : Prop where
  inj : Injection h (h.first X) (h.first Y) f

theorem injHom_class {X Y f : M → M} (cX : h.ClassMap X) (cY : h.ClassMap Y) (cf : h.ClassMap f) :
    {p | L.InjHom (X p) (Y p) (f p)} ∈ classes := by
  convert h.class_conj (L.hom_class cX cY cf)
    (ModelOps.injection_class h (cX.comp h h.classMap_first) (cY.comp h h.classMap_first) cf) using 1
  ext p
  exact ⟨fun z => ⟨z.toHom,z.inj⟩,fun z => ⟨z.1,z.2⟩⟩

theorem InjHom.id {X : M} (sX : L.Structure X) : L.InjHom X X (h.identity (h.first X)) :=
  ⟨Hom.id sX,ModelOps.inclusion_injection h (fun _ m => m)⟩

theorem InjHom.comp {L : RelationalLanguage N} {X Y Z f g : M} (F : L.InjHom X Y f) (sX : L.Structure X) (G : L.InjHom Y Z g) :
    L.InjHom X Z (h.compose f g) := ⟨F.toHom.comp sX G.toHom,F.inj.then_inj G.inj⟩

/-- The set of injective homomorphisms from X to Y. -/
def injections (X Y : M) := h.classSection (L.injHom_class (h.classMap_first.comp h h.classMap_first)
  (h.classMap_first.comp h h.classMap_second) h.classMap_second) (h.opair X Y) (h.functions (h.first X) (h.first Y))

theorem mem_injections {X Y f : M} : r f (L.injections X Y) ↔ L.InjHom X Y f := by
  simp only [injections,h.mem_classSection,Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair,h.mem_functions]
  exact ⟨And.right,fun z => ⟨z.func,z⟩⟩

theorem injections_class {X Y : M → M} (cX : h.ClassMap X) (cY : h.ClassMap Y) :
    h.ClassMap (fun p => L.injections (X p) (Y p)) := h.classMap_classSection _ (cX.pair h cY)
      (ModelOps.classMap_functions h (cX.comp h h.classMap_first) (cY.comp h h.classMap_first))

/-- The category of a set of L-structures and the injective homomorphisms. -/
structure Category where
  objects : M
  valid : ∀ C, r C objects → L.Structure C

namespace Category
variable {L} (C : L.Category)
private def vertices := h.unionSet (h.classImage h.classMap_first C.objects)
private theorem vertices_subset {X : M} (m : r X C.objects) : SubsetOf r (h.first X) C.vertices :=
  fun _ v => (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage h.classMap_first _ _).2 ⟨X,m,rfl⟩,v⟩

def arrows := (h.separation _ (L.injHom_class h.classMap_first (h.classMap_second.comp h h.classMap_first)
  (h.classMap_second.comp h h.classMap_second)) (h.product C.objects
    (h.product C.objects (h.powerSet (h.product C.vertices C.vertices))))).choose

theorem mem_arrows {t : M} : r t C.arrows ↔ ∃ X, r X C.objects ∧ ∃ Y, r Y C.objects ∧
    ∃ f, L.InjHom X Y f ∧ t=tag h X Y f := by
  let c := L.injHom_class h.classMap_first (h.classMap_second.comp h h.classMap_first) (h.classMap_second.comp h h.classMap_second)
  have spec := (h.separation _ c (h.product C.objects (h.product C.objects (h.powerSet (h.product C.vertices C.vertices))))).choose_spec t
  constructor
  · intro m
    obtain ⟨m,hf⟩ := spec.1 m
    obtain ⟨X,mX,p,mp,rfl⟩ := h.mem_product.1 m
    obtain ⟨Y,mY,f,_,rfl⟩ := h.mem_product.1 mp
    exact ⟨X,mX,Y,mY,f,by simpa only [Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair] using hf,rfl⟩
  · rintro ⟨X,mX,Y,mY,f,hf,rfl⟩
    have fb : SubsetOf r f (h.product C.vertices C.vertices) := by
      intro e me
      obtain ⟨x,y,mx,my,eq⟩ := hf.func.1 e me
      exact h.ordered_iff.1 eq ▸ h.pair_mem_product.2 ⟨C.vertices_subset mX _ mx,C.vertices_subset mY _ my⟩
    exact (spec.2 ⟨h.pair_mem_product.2 ⟨mX,h.pair_mem_product.2 ⟨mY,(h.mem_powerSet _ _).2 fb⟩⟩,
      by simpa only [tag,Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair] using hf⟩)

theorem tag_mem {X Y f : M} : r (tag h X Y f) C.arrows ↔ r X C.objects ∧ r Y C.objects ∧ L.InjHom X Y f := by
  rw [C.mem_arrows]
  constructor
  · rintro ⟨x,mx,y,my,g,hg,e⟩
    obtain ⟨rfl,p⟩ := h.opair_inj e
    obtain ⟨rfl,rfl⟩ := h.opair_inj p
    exact ⟨mx,my,hg⟩
  · rintro ⟨mx,my,hf⟩
    exact ⟨_,mx,_,my,_,hf,rfl⟩

theorem identity_mem {X : M} (mX : r X C.objects) : r (identity h X) C.arrows :=
  C.tag_mem.2 ⟨mX,mX,InjHom.id L (C.valid X mX)⟩

theorem comp_mem {f g : M} (mf : r f C.arrows) (mg : r g C.arrows) (same : target h f=source h g) : r (comp h f g) C.arrows := by
  obtain ⟨X,mX,Y,_,a,ha,rfl⟩ := C.mem_arrows.1 mf
  obtain ⟨Y',_,Z,mZ,b,hb,rfl⟩ := C.mem_arrows.1 mg
  simp only [source_tag,target_tag] at same
  subst Y'
  simpa only [comp,source_tag,target_tag,arrow_tag,C.tag_mem] using And.intro mX (And.intro mZ (ha.comp (C.valid X mX) hb))

theorem comp_assoc {f g t : M} (mf : r f C.arrows) (mg : r g C.arrows) (mt : r t C.arrows)
    (fg : target h f=source h g) (gt : target h g=source h t) : comp h (comp h f g) t=comp h f (comp h g t) := by
  obtain ⟨X,_,Y,_,a,ha,rfl⟩ := C.mem_arrows.1 mf
  obtain ⟨Y',_,Z,_,b,hb,rfl⟩ := C.mem_arrows.1 mg
  obtain ⟨Z',_,W,_,d,hd,rfl⟩ := C.mem_arrows.1 mt
  simp only [target_tag,source_tag] at fg gt
  subst Y'
  subst Z'
  simp only [comp,source_tag,target_tag,arrow_tag]
  apply congrArg (tag h X W)
  apply h.function_ext (h.compose_function (h.compose_function ha.func hb.func) hd.func) (h.compose_function ha.func (h.compose_function hb.func hd.func))
  intro x mx
  rw [h.compose_value (h.compose_function ha.func hb.func) mx,h.compose_value ha.func mx,h.compose_value ha.func mx,h.compose_value hb.func (h.value_mem ha.func mx)]

end Category

def GenericReverseSystem.category (T : L.GenericReverseSystem) (κ : M) : L.Category where
  objects := T.objects κ
  valid _ m := (T.mem_objects.1 m).2.1

end
end Cotorsion.GBC.RelationalLanguage
