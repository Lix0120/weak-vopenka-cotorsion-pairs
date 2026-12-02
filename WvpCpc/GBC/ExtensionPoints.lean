import WvpCpc.GBC.PushoutTower

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace Model
variable (h)
theorem domain_in {a b f : M} (hf : IsFunction r a b f) : ∀ p, r p f → InDomain r a p := by
  intro p hp
  obtain ⟨x,y,hx,_,e⟩ := hf.1 p hp
  exact ⟨x,hx,y,e⟩

/-- Replacement for a definable family of solutions u(i,x)=v(i,x), with x in K(i). -/
theorem equation_table {K u v : M → M} (hK : h.ClassMap K) (hu : h.ClassMap u) (hv : h.ClassMap v) (a : M)
    (exists_sol : ∀ i, r i a → ∃ x, r x (K i) ∧ u (h.opair i x) = v (h.opair i x)) :
    ∃ b f, IsFunction r a b f ∧ ∀ i, r i a → r (h.value f i) (K i) ∧ u (h.opair i (h.value f i)) = v (h.opair i (h.value f i)) := by
  let φ : Elementary 2 1 := .ex (.ex ((Elementary.ordered 1 0 (Fin.succ (Fin.succ 0))).conj
    ((Elementary.pred 1 (Fin.succ (Fin.succ 0))).conj (.ex ((Elementary.relation 0 (Fin.succ (Fin.succ 0)) 0).conj (.mem 1 0))))))
  let C := ![h.classGraph K,{z | u z = v z}]
  have he := h.comprehension φ C (fun i => by fin_cases i <;> first | exact hK | exact hu.equalizer h hv) Fin.elim0
  have ev (i x : M) : Rel r (φ.classOf r C Fin.elim0) i x ↔ r x (K i) ∧ u (h.opair i x) = v (h.opair i x) := by
    rw [h.rel_iff]
    simp [φ,Elementary.classOf,Elementary.realize,C,h.ordered_iff,h.rel_classGraph,Set.mem_def]
    constructor
    · rintro ⟨s,t,e,eq,mem⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj e
      change ∃ z, z = K i ∧ r x z at mem
      exact ⟨by simpa using mem,eq⟩
    · rintro ⟨mem,eq⟩
      exact ⟨i,x,rfl,eq,K i,rfl,mem⟩
  obtain ⟨f,hf,ef⟩ := h.choiceMap he
  obtain ⟨b,t,ht,et,_⟩ := hf.onSet h a
  refine ⟨b,t,ht,fun i hi => ?_⟩
  rw [et i hi]
  exact (ev _ _).1 (ef _ (let ⟨z,hz⟩ := exists_sol i hi; ⟨z,(ev _ _).2 hz⟩))

end Model
namespace InternalModule
variable {R : RingFields M} {B E A : Fields M} {j p : M}
theorem ExactSequence.difference (seq : ExactSequence h (R 0) B E A j p) (hE : RightModule h R E) (hA : RightModule h R A)
    {x y : M} (hx : r x (E 0)) (hy : r y (E 0)) (e : h.value p x = h.value p y) :
    ∃! d, r d (B 0) ∧ x = h.bin (E 2) (h.value j d) y := by
  obtain ⟨s,hs,es⟩ := hE.difference hx hy
  have ee := seq.right.map_add s hs y hy
  rw [← es,e] at ee
  have py := h.value_mem seq.right.func hy
  have zero := hA.add_right_cancel (h.value_mem seq.right.func hs) hA.zero_mem py (ee.symm.trans (hA.zero_add _ py).symm)
  obtain ⟨d,hd,ed⟩ := (seq.exact s hs).1 zero
  refine ⟨d,⟨hd,by rwa [ed]⟩,fun t hT => seq.injective _ hT.1 _ hd ?_⟩
  exact hE.add_right_cancel (h.value_mem seq.left.func hT.1) (h.value_mem seq.left.func hd) hy
    (hT.2.symm.trans (by rwa [ed]))

namespace Cofiltration
variable {η : M} (T : Cofiltration h R η)
theorem ext_points {a : M} (aη : OrdLE r a η) (nz : a ≠ h.emptySet) (lim : h.successor (h.unionSet a) ≠ a)
    {x y : M} (hx : r x (T.K a 0)) (hy : r y (T.K a 0))
    (e : ∀ i, r i a → h.value (T.map i a) x = h.value (T.map i a) y) : x = y := by
  have hm := ((h.classMap_id.pair h (h.classMap_const a)).comp h T.transition_class).apply h (h.classMap_const x)
  obtain ⟨_,s,hs,ev,_⟩ := hm.onSet h a
  change ∀ i, r i a → h.value s i = h.value (T.map i a) x at ev
  have H := T.limit a aη nz lim s (Model.domain_in hs) hs.2 (fun i hi => by rw [ev _ hi]; exact h.value_mem (T.linear _ _ aη (Or.inl hi)).func hx)
    (fun i hi j ji => by rw [ev i hi,ev j ((aη.ordinal T.ordinal).1 i hi j ji)]; exact T.comp j i a aη (Or.inl hi) (Or.inl ji) x hx)
  exact H.unique ⟨hx,fun i hi => (ev _ hi).symm⟩ ⟨hy,fun i hi => (e _ hi).symm.trans (ev _ hi).symm⟩

namespace Pushouts
variable {T} (P : Pushouts T E A j p) (hE : RightModule h R E) (hA : RightModule h R A) (seq : ExactSequence h (R 0) (T.K η) E A j p)
include hE hA seq
theorem ext_points {a : M} (aη : OrdLE r a η) (nz : a ≠ h.emptySet) (lim : h.successor (h.unionSet a) ≠ a)
    {x y : M} (hx : r x (P.obj a 0)) (hy : r y (P.obj a 0))
    (e : ∀ i, r i a → h.value (P.map i a) x = h.value (P.map i a) y) : x = y := by
  have za := h.empty_mem_ordinal (aη.ordinal T.ordinal) nz
  let Pa := P.stage a aη
  have mz := P.map_spec hE seq aη (Or.inl za)
  have pt := (mz.on_target x hx).symm.trans ((congrArg _ (e _ za)).trans (mz.on_target y hy))
  obtain ⟨d,⟨hd,ed⟩,_⟩ := Pa.exact.difference Pa.quotient_spec.module hA hx hy pt
  change x = h.bin (P.obj a 2) (h.value (P.inc a) d) y at ed
  have hK := T.module a aη
  have dz : d = T.K a 1 := T.ext_points aη nz lim hd hK.zero_mem (fun i hi => by
    have iη := OrdLE.trans (Or.inl hi) aη T.ordinal
    let Pi := P.stage i iη
    have m := P.map_spec hE seq aη (Or.inl hi)
    have ee := m.linear.map_add _ (h.value_mem Pa.exact.left.func hd) _ hy
    change h.value (P.map i a) (h.bin (P.obj a 2) (h.value (P.inc a) d) y) = h.bin (P.obj i 2) _ _ at ee
    rw [← ed,e _ hi] at ee
    have z := Pi.quotient_spec.module.add_right_cancel (h.value_mem m.linear.func (h.value_mem Pa.exact.left.func hd))
      Pi.quotient_spec.module.zero_mem (h.value_mem m.linear.func hy) (ee.symm.trans (Pi.quotient_spec.module.zero_add _ (h.value_mem m.linear.func hy)).symm)
    have f := T.linear i a aη (Or.inl hi)
    exact Pi.exact.injective _ (h.value_mem f.func hd) _ (h.value_mem f.func hK.zero_mem)
      ((m.on_kernel d hd).symm.trans (z.trans ((Pi.exact.left.map_zero h (T.module i iη) Pi.quotient_spec.module).symm.trans (congrArg (h.value Pi.inclusion) (f.map_zero h hK (T.module i iη)).symm)))))
  change x = h.bin (Pa.obj 2) (h.value Pa.inclusion d) y at ed
  rw [dz,Pa.exact.left.map_zero h hK Pa.quotient_spec.module,Pa.quotient_spec.module.zero_add _ hy] at ed
  exact ed

end Pushouts
end Cofiltration
end InternalModule
end Cotorsion.GBC
