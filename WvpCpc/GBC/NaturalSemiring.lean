import WvpCpc.GBC.NaturalArithmetic

namespace Cotorsion.GBC.Wilson.NaturalNumbers
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem plus_zero {x : M} (hx : r x N.set) : N.plus x h.emptySet = x := by
  apply N.induction_eq (N.plus_class h.classMap_id (h.classMap_const _)) h.classMap_id (N.zero_plus N.zero) _ x hx
  exact fun k hk ih => (N.succ_plus hk N.zero).trans (congrArg h.successor ih)

theorem plus_succ {x y : M} (hx : r x N.set) (hy : r y N.set) : N.plus x (h.successor y) = h.successor (N.plus x y) := by
  apply N.induction_eq (N.plus_class h.classMap_id (h.classMap_const _))
    ((N.plus_class h.classMap_id (h.classMap_const y)).comp h h.classMap_successor) _ _ x hx
  · exact (N.zero_plus (N.succ hy)).trans (congrArg h.successor (N.zero_plus hy).symm)
  · intro k hk ih
    exact (N.succ_plus hk (N.succ hy)).trans (congrArg h.successor (ih.trans (N.succ_plus hk hy).symm))

theorem plus_comm {x y : M} (hx : r x N.set) (hy : r y N.set) : N.plus x y = N.plus y x := by
  apply N.induction_eq (N.plus_class h.classMap_id (h.classMap_const y)) (N.plus_class (h.classMap_const y) h.classMap_id) _ _ x hx
  · exact (N.zero_plus hy).trans (N.plus_zero hy).symm
  · exact fun k hk ih => (N.succ_plus hk hy).trans ((congrArg h.successor ih).trans (N.plus_succ hy hk).symm)

theorem plus_assoc {x y z : M} (hx : r x N.set) (hy : r y N.set) (hz : r z N.set) : N.plus (N.plus x y) z = N.plus x (N.plus y z) := by
  apply N.induction_eq (N.plus_class (N.plus_class h.classMap_id (h.classMap_const y)) (h.classMap_const z))
    (N.plus_class h.classMap_id (h.classMap_const (N.plus y z))) _ _ x hx
  · change N.plus (N.plus h.emptySet y) z = N.plus h.emptySet (N.plus y z)
    rw [N.zero_plus hy,N.zero_plus (N.plus_mem hy hz)]
  · intro k hk ih
    change N.plus (N.plus (h.successor k) y) z = N.plus (h.successor k) (N.plus y z)
    rw [N.succ_plus hk hy,N.succ_plus (N.plus_mem hk hy) hz,N.succ_plus hk (N.plus_mem hy hz)]
    exact congrArg h.successor ih

theorem plus_left_cancel {x y z : M} (hx : r x N.set) (hy : r y N.set) (hz : r z N.set)
    (e : N.plus x y = N.plus x z) : y = z := by
  by_contra ne
  let E := {k | N.plus k y = N.plus k z}
  have cE : E ∈ classes := (N.plus_class h.classMap_id (h.classMap_const y)).equalizer h (N.plus_class h.classMap_id (h.classMap_const z))
  have base : h.emptySet ∉ E := fun eqn => ne ((N.zero_plus hy).symm.trans (eqn.trans (N.zero_plus hz)))
  have step : ∀ k, r k N.set → k ∉ E → h.successor k ∉ E := by
    intro k hk ih eqn
    change N.plus (h.successor k) y = N.plus (h.successor k) z at eqn
    rw [N.succ_plus hk hy,N.succ_plus hk hz] at eqn
    exact ih ((h.union_successor (Model.ordinal_mem N.ordinal (N.plus_mem hk hy))).symm.trans
      ((congrArg h.unionSet eqn).trans (h.union_successor (Model.ordinal_mem N.ordinal (N.plus_mem hk hz)))))
  exact N.induction_class (h.class_neg cE) base step x hx e

private theorem plus_swap {x y z : M} (hx : r x N.set) (hy : r y N.set) (hz : r z N.set) :
    N.plus x (N.plus y z) = N.plus y (N.plus x z) := by rw [← N.plus_assoc hx hy hz,N.plus_comm hx hy,N.plus_assoc hy hx hz]

theorem times_zero {x : M} (hx : r x N.set) : N.times x h.emptySet = h.emptySet := by
  apply N.induction_eq (N.times_class h.classMap_id (h.classMap_const _)) (h.classMap_const _) (N.zero_times N.zero) _ x hx
  exact fun k hk ih => (N.succ_times hk N.zero).trans ((N.zero_plus (N.times_mem hk N.zero)).trans ih)

theorem times_succ {x y : M} (hx : r x N.set) (hy : r y N.set) : N.times x (h.successor y) = N.plus x (N.times x y) := by
  apply N.induction_eq (N.times_class h.classMap_id (h.classMap_const _))
    (N.plus_class h.classMap_id (N.times_class h.classMap_id (h.classMap_const y))) _ _ x hx
  · exact (N.zero_times (N.succ hy)).trans ((N.zero_times hy).symm.trans (N.zero_plus (N.times_mem N.zero hy)).symm)
  · intro k hk ih
    change N.times k (h.successor y) = N.plus k (N.times k y) at ih
    change N.times (h.successor k) (h.successor y) = N.plus (h.successor k) (N.times (h.successor k) y)
    rw [N.succ_times hk (N.succ hy),ih,N.succ_times hk hy,N.succ_plus hy (N.plus_mem hk (N.times_mem hk hy)),
      N.succ_plus hk (N.plus_mem hy (N.times_mem hk hy)),N.plus_swap hy hk (N.times_mem hk hy)]

theorem times_comm {x y : M} (hx : r x N.set) (hy : r y N.set) : N.times x y = N.times y x := by
  apply N.induction_eq (N.times_class h.classMap_id (h.classMap_const y)) (N.times_class (h.classMap_const y) h.classMap_id) _ _ x hx
  · exact (N.zero_times hy).trans (N.times_zero hy).symm
  · exact fun k hk ih => (N.succ_times hk hy).trans ((congrArg (N.plus y) ih).trans (N.times_succ hy hk).symm)

theorem plus_times {x y z : M} (hx : r x N.set) (hy : r y N.set) (hz : r z N.set) :
    N.times (N.plus x y) z = N.plus (N.times x z) (N.times y z) := by
  apply N.induction_eq (N.times_class (N.plus_class h.classMap_id (h.classMap_const y)) (h.classMap_const z))
    (N.plus_class (N.times_class h.classMap_id (h.classMap_const z)) (h.classMap_const (N.times y z))) _ _ x hx
  · change N.times (N.plus h.emptySet y) z = N.plus (N.times h.emptySet z) (N.times y z)
    rw [N.zero_plus hy,N.zero_times hz,N.zero_plus (N.times_mem hy hz)]
  · intro k hk ih
    change N.times (N.plus k y) z = N.plus (N.times k z) (N.times y z) at ih
    change N.times (N.plus (h.successor k) y) z = N.plus (N.times (h.successor k) z) (N.times y z)
    rw [N.succ_plus hk hy,N.succ_times (N.plus_mem hk hy) hz,ih,N.succ_times hk hz,N.plus_assoc hz (N.times_mem hk hz) (N.times_mem hy hz)]

theorem times_assoc {x y z : M} (hx : r x N.set) (hy : r y N.set) (hz : r z N.set) :
    N.times (N.times x y) z = N.times x (N.times y z) := by
  apply N.induction_eq (N.times_class (N.times_class h.classMap_id (h.classMap_const y)) (h.classMap_const z))
    (N.times_class h.classMap_id (h.classMap_const (N.times y z))) _ _ x hx
  · change N.times (N.times h.emptySet y) z = N.times h.emptySet (N.times y z)
    rw [N.zero_times hy,N.zero_times hz,N.zero_times (N.times_mem hy hz)]
  · intro k hk ih
    change N.times (N.times k y) z = N.times k (N.times y z) at ih
    change N.times (N.times (h.successor k) y) z = N.times (h.successor k) (N.times y z)
    rw [N.succ_times hk hy,N.plus_times hy (N.times_mem hk hy) hz,ih,N.succ_times hk (N.times_mem hy hz)]

/-- The elements of the internal ω as a commutative semiring. -/
def Element := {x : M // r x N.set}

namespace Element
variable {N}
instance : Zero N.Element := ⟨⟨_,N.zero⟩⟩
instance : One N.Element := ⟨⟨_,N.succ N.zero⟩⟩
instance : Add N.Element := ⟨fun x y => ⟨_,N.plus_mem x.2 y.2⟩⟩
instance : Mul N.Element := ⟨fun x y => ⟨_,N.times_mem x.2 y.2⟩⟩

instance : AddCommMonoid N.Element where
  add_assoc x y z := Subtype.ext (N.plus_assoc x.2 y.2 z.2)
  zero_add x := Subtype.ext (N.zero_plus x.2)
  add_zero x := Subtype.ext (N.plus_zero x.2)
  add_comm x y := Subtype.ext (N.plus_comm x.2 y.2)
  nsmul := nsmulRec

instance : CommSemiring N.Element where
  mul_assoc x y z := Subtype.ext (N.times_assoc x.2 y.2 z.2)
  mul_comm x y := Subtype.ext (N.times_comm x.2 y.2)
  one_mul x := Subtype.ext (by change N.times (h.successor h.emptySet) x.1 = x.1; rw [N.succ_times N.zero x.2,N.zero_times x.2,N.plus_zero x.2])
  mul_one x := Subtype.ext (by change N.times x.1 (h.successor h.emptySet) = x.1; rw [N.times_succ x.2 N.zero,N.times_zero x.2,N.plus_zero x.2])
  zero_mul x := Subtype.ext (N.zero_times x.2)
  mul_zero x := Subtype.ext (N.times_zero x.2)
  right_distrib x y z := Subtype.ext (N.plus_times x.2 y.2 z.2)
  left_distrib x y z := Subtype.ext (by
    change N.times x.1 (N.plus y.1 z.1) = N.plus (N.times x.1 y.1) (N.times x.1 z.1)
    rw [N.times_comm x.2 (N.plus_mem y.2 z.2),N.plus_times y.2 z.2 x.2,N.times_comm y.2 x.2,N.times_comm z.2 x.2])

instance : IsCancelAdd N.Element where
  add_left_cancel a b c e := Subtype.ext (N.plus_left_cancel a.2 b.2 c.2 (congrArg Subtype.val e))
  add_right_cancel a b c e := by rw [add_comm a b,add_comm c b] at e; exact Subtype.ext (N.plus_left_cancel b.2 a.2 c.2 (congrArg Subtype.val e))

end Element
end
end Cotorsion.GBC.Wilson.NaturalNumbers
