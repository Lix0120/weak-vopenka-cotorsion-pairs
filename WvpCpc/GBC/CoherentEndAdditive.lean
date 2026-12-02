import WvpCpc.GBC.CoherentEndFunctions

namespace Cotorsion.GBC.InternalModule.CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

def addition (I a H : M) := operation H H (sumMap_class (h:=h) I a h.classMap_first h.classMap_second)

theorem addition_eq {I a H f g : M} (mf : r f H) (mg : r g H) :
    h.bin (addition (h:=h) I a H) f g=sumMap (h:=h) I a f g := by
  simpa only [h.first_pair,h.second_pair] using operation_value (sumMap_class I a h.classMap_first h.classMap_second) mf mg

theorem pointwise_additive {I H V z a : M} (B : Additive h V z a)
    (fn : ∀ f, r f H → IsFunction r I V f) (zero : r (constantMap h I z) H)
    (sum : ∀ {f g}, r f H → r g H → r (sumMap (h:=h) I a f g) H)
    (neg : ∀ {f}, r f H → r (h.compose f B.negMap) H) :
    Additive h H (constantMap h I z) (addition (h:=h) I a H) := by
  have addFunc : IsFunction r H (h.functions H H) (addition (h:=h) I a H) := by
    apply operation_func
    intro f mf g mg
    simpa only [h.first_pair,h.second_pair] using sum mf mg
  have eval {f g i : M} (mf : r f H) (mg : r g H) (mi : r i I) :
      h.value (h.bin (addition (h:=h) I a H) f g) i=h.bin a (h.value f i) (h.value g i) :=
    (congrArg (h.value · i) (addition_eq mf mg)).trans (sumMap_value a mi)
  have ext {f g : M} (mf : r f H) (mg : r g H) := h.function_ext (fn f mf) (fn g mg)
  have sm {f g : M} (mf : r f H) (mg : r g H) := h.bin_mem addFunc mf mg
  have atMem {f i : M} (mf : r f H) (mi : r i I) := h.value_mem (fn f mf) mi
  refine ⟨zero,addFunc,?_,?_,?_,?_⟩
  · intro x mx y my w mw
    apply ext (sm (sm mx my) mw) (sm mx (sm my mw))
    intro i mi
    rw [eval (sm mx my) mw mi,eval mx my mi,eval mx (sm my mw) mi,eval my mw mi,B.assoc _ (atMem mx mi) _ (atMem my mi) _ (atMem mw mi)]
  · intro x mx
    apply ext (sm zero mx) mx
    intro i mi
    rw [eval zero mx mi,constantMap_value h z mi,B.zero_add _ (atMem mx mi)]
  · intro x mx
    refine ⟨_,neg mx,ext (sm (neg mx) mx) zero ?_⟩
    intro i mi
    rw [eval (neg mx) mx mi,h.compose_value (fn x mx) mi,constantMap_value h _ mi]
    let b : B.Element := ⟨_,atMem mx mi⟩
    exact congrArg Subtype.val (neg_add_cancel b)
  · intro x mx y my
    apply ext (sm mx my) (sm my mx)
    intro i mi
    rw [eval mx my mi,eval my mx mi,B.comm _ (atMem mx mi) _ (atMem my mi)]

variable {R : RingFields M} {X Y : Fields M}
abbrev homsOf (R : RingFields M) (X Y : Fields M) := homs (h:=h) (R 0) X Y

theorem homs_additive (A : RightModule h R X) (B : RightModule h R Y) :
    Additive h (homsOf (h:=h) R X Y) (constantMap h (X 0) (Y 1)) (addition (h:=h) (X 0) (Y 2) (homsOf (h:=h) R X Y)) :=
  pointwise_additive B.toAdditive (fun _ f => (mem_homs.1 f).func) (mem_homs.2 (zero_linear h A B))
    (fun f g => mem_homs.2 (sumMap_linear A B (mem_homs.1 f) (mem_homs.1 g)))
    (fun f => mem_homs.2 (Linear.compose h A (mem_homs.1 f) (negMap_linear B)))

end
end Cotorsion.GBC.InternalModule.CoherentEnd
