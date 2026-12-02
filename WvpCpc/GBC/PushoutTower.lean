import WvpCpc.GBC.Cofiltration

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace Model
variable (h)
noncomputable section

private def pairValues (z : M) := h.opair (h.value (h.first (h.first z)) (h.second z)) (h.value (h.second (h.first z)) (h.second z))
private theorem classMap_pairValues : h.ClassMap h.pairValues :=
  ((h.classMap_first.comp h h.classMap_first).apply h h.classMap_second).pair h
    ((h.classMap_first.comp h h.classMap_second).apply h h.classMap_second)

/-- The graph of the map induced by f and g on their common domain. -/
def induced (U f g : M) := h.range (h.table h.pairValues h.classMap_pairValues (h.opair f g) U)

theorem classMap_induced {U f g : M → M} (hU : h.ClassMap U) (hf : h.ClassMap f) (hg : h.ClassMap g) :
    h.ClassMap (fun s => h.induced (U s) (f s) (g s)) :=
  (ClassMap.table_params h h.classMap_pairValues (hf.pair h hg) hU).comp h h.classMap_range

theorem mem_induced {U f g z : M} : r z (h.induced U f g) ↔ ∃ x, r x U ∧ z = h.opair (h.value f x) (h.value g x) := by
  simp only [induced,h.mem_range,h.graphEntry_iff,h.mem_table]
  constructor
  · rintro ⟨_,x,hx,eq⟩
    exact ⟨x,hx,by simpa [pairValues] using (h.opair_inj eq).2⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,x,hx,by simp [pairValues]⟩

theorem induced_eq {U X Y f g a : M} (hf : IsFunction r U X f) (ha : IsFunction r X Y a)
    (onto : ∀ y, r y X → ∃ x, r x U ∧ h.value f x = y)
    (comm : ∀ x, r x U → h.value a (h.value f x) = h.value g x) : h.induced U f g = a := by
  apply h.extensional
  intro z
  rw [h.mem_induced]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← comm x hx]
    exact h.graphEntry_iff.1 (h.entry_value ha (h.value_mem hf hx))
  · intro hz
    obtain ⟨y,w,hy,_,eq⟩ := ha.1 _ hz
    obtain ⟨x,hx,rfl⟩ := onto _ hy
    exact ⟨x,hx,(h.ordered_iff.1 eq).trans (congrArg (h.opair _) ((h.value_eq_of_entry ha hy ⟨z,hz,eq⟩).symm.trans (comm x hx)))⟩

end
end Model
namespace InternalModule.Cofiltration
variable {R : RingFields M} {η : M} (T : Cofiltration h R η) (E A : Fields M) (j p : M)
noncomputable section

structure Pushouts where
  data : M → M
  internal : h.ClassMap data
  spec : ∀ i, OrdLE r i η → ∃ P : ExtensionAlong (h:=h) R (T.K η) E A j p (T.K i) (T.map i η),
    data i = ExtensionAlong.dataCode h P.obj P.quotient P.inclusion P.projection

theorem pushouts_exist (ring : RingAxioms h R) (hE : RightModule h R E) (hA : RightModule h R A)
    (seq : ExactSequence h (R 0) (T.K η) E A j p) : Nonempty (Pushouts T E A j p) := by
  obtain ⟨F,hF,Fspec⟩ := ExtensionAlong.choice ring (T.module η (Or.inr rfl)) hE hA seq
  let u (i : M) := h.opair (code h (T.K i)) (T.map i η)
  have hc := ((T.internal 0).pair h (T.internal 1)).pair h ((T.internal 2).pair h (T.internal 3))
  have hf := (h.classMap_id.pair h (h.classMap_const η)).comp h T.transition_class
  exact ⟨⟨F ∘ u,(hc.pair h hf).comp h hF,fun i hi => Fspec _ _ (T.module i hi) (T.linear i η (Or.inr rfl) hi) (T.onto i η (Or.inr rfl) hi)⟩⟩

namespace Pushouts
variable {T E A j p} (P : Pushouts T E A j p)
def obj (i : M) := readFields h (h.first (P.data i))
def q (i : M) := h.first (h.second (P.data i))
def inc (i : M) := h.first (h.second (h.second (P.data i)))
def proj (i : M) := h.second (h.second (h.second (P.data i)))

theorem obj_class (k : Fin 4) : h.ClassMap (fun i => P.obj i k) := by
  have g := P.internal.comp h h.classMap_first
  have l := g.comp h h.classMap_first
  have r := g.comp h h.classMap_second
  fin_cases k
  · exact l.comp h h.classMap_first
  · exact l.comp h h.classMap_second
  · exact r.comp h h.classMap_first
  · exact r.comp h h.classMap_second

theorem q_class : h.ClassMap P.q := (P.internal.comp h h.classMap_second).comp h h.classMap_first
theorem inc_class : h.ClassMap P.inc := ((P.internal.comp h h.classMap_second).comp h h.classMap_second).comp h h.classMap_first
theorem proj_class : h.ClassMap P.proj := ((P.internal.comp h h.classMap_second).comp h h.classMap_second).comp h h.classMap_second

private theorem stage_spec {i : M} (hi : OrdLE r i η) :
    ExtensionAlong.Spec h R (T.K η) E A j p (T.K i) (T.map i η) (P.obj i) (P.q i) (P.inc i) (P.proj i) := by
  obtain ⟨Q,eq⟩ := P.spec i hi
  simp only [obj,q,inc,proj,eq,ExtensionAlong.dataCode,h.first_pair,h.second_pair,readFields_code]
  exact ⟨Q.quotient_spec,Q.exact,Q.left_comm,Q.right_comm⟩

def stage (i : M) (hi : OrdLE r i η) : ExtensionAlong (h:=h) R (T.K η) E A j p (T.K i) (T.map i η) :=
  ⟨P.obj i,P.q i,P.inc i,P.proj i,(P.stage_spec hi).1,(P.stage_spec hi).2.1,(P.stage_spec hi).2.2.1,(P.stage_spec hi).2.2.2⟩

def map (i k : M) := h.induced (E 0) (P.q k) (P.q i)
theorem map_class : h.ClassMap (fun z => P.map (h.first z) (h.second z)) :=
  h.classMap_induced (h.classMap_const _) (h.classMap_second.comp h P.q_class) (h.classMap_first.comp h P.q_class)

variable (hE : RightModule h R E) (seq : ExactSequence h (R 0) (T.K η) E A j p)
include hE seq
theorem map_spec {i k : M} (kη : OrdLE r k η) (ik : OrdLE r i k) :
    ExtensionAlong.Map (P.stage i (OrdLE.trans ik kη T.ordinal)) (P.stage k kη) (T.map i k) (P.map i k) := by
  let iη := OrdLE.trans ik kη T.ordinal
  obtain ⟨a,ha,_⟩ := ExtensionAlong.map_exists (P.stage i iη) (P.stage k kη) (T.module η (Or.inr rfl)) hE
    (T.module i iη) (T.module k kη) seq (T.linear i η (Or.inr rfl) iη) (T.linear k η (Or.inr rfl) kη)
    (T.onto k η (Or.inr rfl) kη) (T.linear i k kη ik) (T.comp i k η (Or.inr rfl) kη ik)
  have eq : P.map i k = a := h.induced_eq (P.stage k kη).quotient_spec.linear.func ha.linear.func (P.stage k kη).quotient_spec.onto ha.on_source
  rwa [eq]

theorem comp {i k l : M} (lη : OrdLE r l η) (kl : OrdLE r k l) (ik : OrdLE r i k) {x : M} (hx : r x (P.obj l 0)) :
    h.value (P.map i k) (h.value (P.map k l) x) = h.value (P.map i l) x := by
  obtain ⟨e,he,rfl⟩ := (P.stage l lη).quotient_spec.onto x hx
  have m₂ := P.map_spec hE seq lη kl
  have m₁ := P.map_spec hE seq (OrdLE.trans kl lη T.ordinal) ik
  have m := P.map_spec hE seq lη (OrdLE.trans ik kl (lη.ordinal T.ordinal))
  exact ((congrArg (h.value (P.map i k)) (m₂.on_source e he)).trans (m₁.on_source e he)).trans (m.on_source e he).symm

end Pushouts
end
end InternalModule.Cofiltration
end Cotorsion.GBC
