import WvpCpc.GBC.InternalAlgebra

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

structure Diagram (M : Type u) where
  I : M
  U : M
  Z : M
  A : M
  S : M
  E : M
  P : M

namespace Diagram
variable (D : Diagram M)
noncomputable section

def stage (i : M) : Fields M := ![h.value D.U i,h.value D.Z i,h.value D.A i,h.value D.S i]
def transition (i j : M) := h.value D.P (h.opair i j)
def limitCarrier := h.sections D.I D.U D.E D.P

structure WellFormed (R : RingFields M) : Prop where
  module : ∀ i, r i D.I → RightModule h R (D.stage h i)
  linear : ∀ i, r i D.I → ∀ j, r j D.I → r (h.opair i j) D.E →
    Linear h (R 0) (D.stage h j) (D.stage h i) (D.transition h i j)

structure Operations (R : RingFields M) where
  zero : M
  add : M
  smul : M
  zero_mem : r zero (D.limitCarrier h)
  add_func : IsFunction r (D.limitCarrier h) (h.functions (D.limitCarrier h) (D.limitCarrier h)) add
  smul_func : IsFunction r (R 0) (h.functions (D.limitCarrier h) (D.limitCarrier h)) smul
  zero_val : ∀ i, r i D.I → h.value zero i = h.value D.Z i
  add_val : ∀ x, r x (D.limitCarrier h) → ∀ y, r y (D.limitCarrier h) → ∀ i, r i D.I →
    h.value (h.bin add x y) i = h.bin (h.value D.A i) (h.value x i) (h.value y i)
  smul_val : ∀ a, r a (R 0) → ∀ x, r x (D.limitCarrier h) → ∀ i, r i D.I →
    h.value (h.bin smul a x) i = h.bin (h.value D.S i) a (h.value x i)

variable {h D} {R : RingFields M}

theorem coord_mem {x i : M} (hx : r x (D.limitCarrier h)) (hi : r i D.I) : r (h.value x i) (h.value D.U i) :=
  (h.mem_sections.1 hx).2.1 i hi

theorem congr_transition {x i j : M} (hx : r x (D.limitCarrier h)) (hi : r i D.I) (hj : r j D.I) (he : r (h.opair i j) D.E) :
    h.value (D.transition h i j) (h.value x j) = h.value x i :=
  (h.mem_sections.1 hx).2.2 i hi j hj he

theorem operations_nonempty (d : D.WellFormed h R) : Nonempty (D.Operations h R) := by
  let z : Expr (Fin 2) := .app (.var 1) (.var 0)
  obtain ⟨zero,⟨hz,ez⟩,_⟩ := h.section_of_term z ![D.Z] (I:=D.I) (U:=D.U) (E:=D.E) (P:=D.P)
    (fun i hi => (d.module i hi).zero_mem) (fun i hi j hj e => (d.linear i hi j hj e).map_zero h (d.module j hj) (d.module i hi))
  let add : Expr (Fin 4) := .app (.app (.app (.var 3) (.var 0)) (.app (.var 2) (.var 0))) (.app (.var 1) (.var 0))
  obtain ⟨a,ha,ea⟩ := h.binary_sections add ![D.A] (D.limitCarrier h) (D.limitCarrier h) D.I D.U D.E D.P
    (fun _ hx _ hy i hi => h.bin_mem (d.module i hi).add_func (coord_mem hx hi) (coord_mem hy hi)) (fun x hx y hy i hi j hj e => by
      exact ((d.linear i hi j hj e).map_add _ (coord_mem hx hj) _ (coord_mem hy hj)).trans
        (congrArg₂ _ (congr_transition hx hi hj e) (congr_transition hy hi hj e)))
  let smul : Expr (Fin 4) := .app (.app (.app (.var 3) (.var 0)) (.var 2)) (.app (.var 1) (.var 0))
  obtain ⟨s,hs,es⟩ := h.binary_sections smul ![D.S] (R 0) (D.limitCarrier h) D.I D.U D.E D.P
    (fun _ hr _ hx i hi => h.bin_mem (d.module i hi).smul_func hr (coord_mem hx hi)) (fun r hr x hx i hi j hj e => by
      exact ((d.linear i hi j hj e).map_smul r hr _ (coord_mem hx hj)).trans (congrArg _ (congr_transition hx hi hj e)))
  exact ⟨⟨zero,a,s,hz,ha,hs,ez,ea,es⟩⟩

namespace Operations
variable (o : D.Operations h R)

def fields : Fields M := ![D.limitCarrier h,o.zero,o.add,o.smul]

theorem add_mem {x y : M} (hx : r x (D.limitCarrier h)) (hy : r y (D.limitCarrier h)) : r (h.bin o.add x y) (D.limitCarrier h) :=
  h.bin_mem o.add_func hx hy

theorem smul_mem {a x : M} (ha : r a (R 0)) (hx : r x (D.limitCarrier h)) : r (h.bin o.smul a x) (D.limitCarrier h) :=
  h.bin_mem o.smul_func ha hx

/-- The internal module equations for the set of compatible families. -/
theorem rightModule (d : D.WellFormed h R) (ring : RingAxioms h R) : RightModule h R o.fields := by
  have eqv {x y : M} (hx : r x (D.limitCarrier h)) (hy : r y (D.limitCarrier h)) := @Model.section_ext _ _ _ h D.I D.U D.E D.P x y hx hy
  have ones (x : M) (hx : r x (D.limitCarrier h)) : h.bin o.smul (R 2) x = x := eqv (o.smul_mem ring.one_mem hx) hx fun i hi =>
    (o.smul_val _ ring.one_mem _ hx _ hi).trans ((d.module i hi).one_smul _ (coord_mem hx hi))
  have zeroes (x : M) (hx : r x (D.limitCarrier h)) : h.bin o.smul (R 1) x = o.zero := eqv (o.smul_mem ring.zero_mem hx) o.zero_mem fun i hi =>
    (o.smul_val _ ring.zero_mem _ hx _ hi).trans (((d.module i hi).zero_smul _ (coord_mem hx hi)).trans (o.zero_val _ hi).symm)
  have sum (a : M) (ha : r a (R 0)) (b : M) (hb : r b (R 0)) (x : M) (hx : r x (D.limitCarrier h)) :
      h.bin o.smul (h.bin (R 3) a b) x = h.bin o.add (h.bin o.smul a x) (h.bin o.smul b x) := by
    have hab := h.bin_mem ring.add_func ha hb
    apply eqv (o.smul_mem hab hx) (o.add_mem (o.smul_mem ha hx) (o.smul_mem hb hx))
    intro i hi
    rw [o.smul_val _ hab _ hx _ hi,o.add_val _ (o.smul_mem ha hx) _ (o.smul_mem hb hx) _ hi,
      o.smul_val _ ha _ hx _ hi,o.smul_val _ hb _ hx _ hi]
    exact (d.module i hi).add_smul a ha b hb _ (coord_mem hx hi)
  refine ⟨⟨o.zero_mem,o.add_func,?_,?_,?_,?_⟩,o.smul_func,ones,?_,?_,?_,sum,zeroes⟩
  · intro x hx y hy z hz
    apply eqv (o.add_mem (o.add_mem hx hy) hz) (o.add_mem hx (o.add_mem hy hz))
    intro i hi
    rw [o.add_val _ (o.add_mem hx hy) _ hz _ hi,o.add_val _ hx _ hy _ hi,
      o.add_val _ hx _ (o.add_mem hy hz) _ hi,o.add_val _ hy _ hz _ hi]
    exact (d.module i hi).assoc _ (coord_mem hx hi) _ (coord_mem hy hi) _ (coord_mem hz hi)
  · intro x hx
    apply eqv (o.add_mem o.zero_mem hx) hx
    intro i hi
    rw [o.add_val _ o.zero_mem _ hx _ hi,o.zero_val _ hi]
    exact (d.module i hi).zero_add _ (coord_mem hx hi)
  · intro x hx
    obtain ⟨a,ha,ea⟩ := ring.inverse (R 2) ring.one_mem
    refine ⟨h.bin o.smul a x,o.smul_mem ha hx,?_⟩
    have e := sum a ha (R 2) ring.one_mem x hx
    rw [ea,zeroes x hx,ones x hx] at e
    exact e.symm
  · intro x hx y hy
    apply eqv (o.add_mem hx hy) (o.add_mem hy hx)
    intro i hi
    rw [o.add_val _ hx _ hy _ hi,o.add_val _ hy _ hx _ hi]
    exact (d.module i hi).comm _ (coord_mem hx hi) _ (coord_mem hy hi)
  · intro a ha b hb x hx
    have hab := h.bin_mem ring.mul_func hb ha
    apply eqv (o.smul_mem hab hx) (o.smul_mem ha (o.smul_mem hb hx))
    intro i hi
    rw [o.smul_val _ hab _ hx _ hi,o.smul_val _ ha _ (o.smul_mem hb hx) _ hi,o.smul_val _ hb _ hx _ hi]
    exact (d.module i hi).mul_smul a ha b hb _ (coord_mem hx hi)
  · intro a ha x hx y hy
    apply eqv (o.smul_mem ha (o.add_mem hx hy)) (o.add_mem (o.smul_mem ha hx) (o.smul_mem ha hy))
    intro i hi
    rw [o.smul_val _ ha _ (o.add_mem hx hy) _ hi,o.add_val _ hx _ hy _ hi,
      o.add_val _ (o.smul_mem ha hx) _ (o.smul_mem ha hy) _ hi,o.smul_val _ ha _ hx _ hi,o.smul_val _ ha _ hy _ hi]
    exact (d.module i hi).smul_add a ha _ (coord_mem hx hi) _ (coord_mem hy hi)
  · intro a ha
    apply eqv (o.smul_mem ha o.zero_mem) o.zero_mem
    intro i hi
    rw [o.smul_val _ ha _ o.zero_mem _ hi,o.zero_val _ hi]
    exact (d.module i hi).smul_zero a ha

end Operations
end
end Diagram
end Cotorsion.GBC.InternalModule
