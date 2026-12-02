import WvpCpc.GBC.ExtensionPoints

namespace Cotorsion.GBC.InternalModule.Cofiltration.Pushouts
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {η : M} {T : Cofiltration h R η} {E A : Fields M} {j p : M}
variable (P : Pushouts T E A j p) (hE : RightModule h R E) (hA : RightModule h R A) (seq : ExactSequence h (R 0) (T.K η) E A j p)
include hE hA seq

/-- A compatible set family of points of the pushed-out extensions has one point at the limit. -/
theorem realizes {a : M} (aη : OrdLE r a η) (nz : a ≠ h.emptySet) (lim : h.successor (h.unionSet a) ≠ a)
    (s : M) (mem : ∀ i, r i a → r (h.value s i) (P.obj i 0))
    (co : ∀ i, r i a → ∀ k, r k i → h.value (P.map k i) (h.value s i) = h.value s k) :
    ∃! y, r y (P.obj a 0) ∧ ∀ i, r i a → h.value (P.map i a) y = h.value s i := by
  have oa := aη.ordinal T.ordinal
  have za := h.empty_mem_ordinal oa nz
  let z := h.emptySet
  let Pz := P.stage z T.zero_le
  obtain ⟨e,he,pe⟩ := seq.surjective _ (h.value_mem Pz.exact.right.func (mem _ za))
  have sub (i : M) (hi : r i a) : OrdLE r i η := OrdLE.trans (Or.inl hi) aη T.ordinal
  let D (i d : M) := r d (T.K i 0) ∧ h.value s i = h.bin (P.obj i 2) (h.value (P.inc i) d) (h.value (P.q i) e)
  have diff (i : M) (hi : r i a) : ∃! d, D i d := by
    let Pi := P.stage i (sub i hi)
    have eq : h.value (P.proj i) (h.value s i) = h.value p e := by
      by_cases iz : i = z
      · exact iz ▸ pe.symm
      · have zi := h.empty_mem_ordinal (Model.ordinal_mem oa hi) iz
        have m := P.map_spec hE seq (sub i hi) (Or.inl zi)
        exact (m.on_target _ (mem _ hi)).symm.trans ((congrArg (h.value (P.proj z)) (co i hi z zi)).trans pe.symm)
    exact Pi.exact.difference Pi.quotient_spec.module hA (mem i hi) (h.value_mem Pi.quotient_spec.linear.func he) (eq.trans (Pi.right_comm e he).symm)
  have lhs := (h.classMap_const s).apply h h.classMap_first
  have fadd := h.classMap_first.comp h (P.obj_class 2)
  have fd := (h.classMap_first.comp h P.inc_class).apply h h.classMap_second
  have fe := (h.classMap_first.comp h P.q_class).apply h (h.classMap_const e)
  obtain ⟨_,d,hd,ed⟩ := h.equation_table (T.internal 0) lhs ((fadd.apply h fd).apply h fe) a (fun i hi => by
    obtain ⟨k,hk⟩ := (diff i hi).exists
    exact ⟨k,hk.1,by simpa [Function.comp,h.first_pair,h.second_pair,Model.bin] using hk.2⟩)
  have spec (i : M) (hi : r i a) : D i (h.value d i) := by
    obtain ⟨hd,eq⟩ := ed i hi
    exact ⟨hd,by simpa [Function.comp,Model.bin] using eq⟩
  have compat (i : M) (hi : r i a) (k : M) (ki : r k i) : h.value (T.map k i) (h.value d i) = h.value d k := by
    have m := P.map_spec hE seq (sub i hi) (Or.inl ki)
    let Pi := P.stage i (sub i hi)
    have ds := spec i hi
    have ex := m.linear.map_add _ (h.value_mem Pi.exact.left.func ds.1) _ (h.value_mem Pi.quotient_spec.linear.func he)
    have eq : h.value s k = h.bin (P.obj k 2) (h.value (P.inc k) (h.value (T.map k i) (h.value d i))) (h.value (P.q k) e) :=
      (co i hi k ki).symm.trans (((congrArg (h.value (P.map k i)) ds.2).trans ex).trans
        (congrArg₂ (h.bin (P.obj k 2)) (m.on_kernel _ ds.1) (m.on_source e he)))
    exact (diff k (oa.1 i hi k ki)).unique ⟨h.value_mem (T.linear k i (sub i hi) (Or.inl ki)).func ds.1,eq⟩ (spec _ (oa.1 i hi k ki))
  obtain ⟨t,⟨ht,et⟩,_⟩ := T.limit a aη nz lim d (Model.domain_in hd) hd.2 (fun i hi => (spec i hi).1) compat
  let Pa := P.stage a aη
  let y := h.bin (P.obj a 2) (h.value (P.inc a) t) (h.value (P.q a) e)
  have hy : r y (P.obj a 0) := h.bin_mem Pa.quotient_spec.module.add_func (h.value_mem Pa.exact.left.func ht) (h.value_mem Pa.quotient_spec.linear.func he)
  have ey (i : M) (hi : r i a) : h.value (P.map i a) y = h.value s i := by
    have m := P.map_spec hE seq aη (Or.inl hi)
    have ex := m.linear.map_add _ (h.value_mem Pa.exact.left.func ht) _ (h.value_mem Pa.quotient_spec.linear.func he)
    exact ex.trans ((congrArg₂ (h.bin (P.obj i 2)) ((m.on_kernel t ht).trans (congrArg (h.value (P.inc i)) (et i hi))) (m.on_source e he)).trans (spec i hi).2.symm)
  exact ⟨y,⟨hy,ey⟩,fun x hx => P.ext_points hE hA seq aη nz lim hx.1 hy (fun i hi => (hx.2 i hi).trans (ey i hi).symm)⟩

end Cotorsion.GBC.InternalModule.Cofiltration.Pushouts
