import WvpCpc.GBC.CoherentRelations

namespace Cotorsion.GBC.InternalModule
open Wilson CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The finite free right module Rⁿ, for n in the natural numbers of the model. -/
def freePower (N : NaturalNumbers h) (R : RingFields M) (n : M) : Fields M :=
  DirectSum.fields N n R (rightRegular h R)

def FinitelyGenerated (N : NaturalNumbers h) (R : RingFields M) (X : Fields M) : Prop :=
  ∃ n, r n N.set ∧ ∃ p, Linear h (R 0) (freePower N R n) X p ∧ Surjection h (freePower N R n 0) (X 0) p

/-- A finite presentation Rᵐ → Rⁿ → X → 0 in the model. -/
def FinitelyPresented (N : NaturalNumbers h) (R : RingFields M) (X : Fields M) : Prop :=
  ∃ m n, r m N.set ∧ r n N.set ∧ ∃ q p,
    Linear h (R 0) (freePower N R m) (freePower N R n) q ∧ Linear h (R 0) (freePower N R n) X p ∧
    Surjection h (freePower N R n 0) (X 0) p ∧
      ∀ z, r z (freePower N R n 0) →
        (h.value p z=X 1 ↔ ∃ w, r w (freePower N R m 0) ∧ h.value q w=z)

/-- Each finitely generated right ideal is finitely presented. -/
def RightCoherent (N : NaturalNumbers h) (R : RingFields M) : Prop :=
  ∀ L, Closed (h:=h) L R (rightRegular h R) →
    FinitelyGenerated N R (submodule h R (rightRegular h R) L) →
    FinitelyPresented N R (submodule h R (rightRegular h R) L)

namespace CoherentEnd.DirectSum

theorem end_rightCoherent (N : NaturalNumbers h) {R : RingFields M} {U : Fields M}
    (ringR : RingAxioms h R) (mU : RightModule h R U) {κ : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (small : CardLE h (U 0) κ) :
    RightCoherent N (ring (h:=h) R (fields N (h.powerSet κ) R U)) := by
  let G := fields N (h.powerSet κ) R U
  let S := ring (h:=h) R G
  have ringS := ring_axioms (module N mU ringR (I:=h.powerSet κ))
  have mS := rightRegular_module h ringS
  rintro L cl ⟨n,mn,p,P,onto⟩
  let D := freePower N S n
  have mD := module N mS ringS (I:=n)
  obtain ⟨y,my,eqn⟩ := relations_principal N ringR mU ok inf small mn (cl.widen P)
  obtain ⟨k,⟨K,one⟩,_⟩ := rightRegular_hom h ringS mD my
  have vk {s : M} (ms : r s (S 0)) : h.value k s=h.bin (D 3) s y :=
    (rightRegular_hom_value h ringS K ms).trans (congrArg (h.bin (D 3) s) one)
  let m := h.successor h.emptySet
  have mm : r m N.set := N.succ N.zero
  have iz : r h.emptySet m := (h.mem_successor _ _).2 (Or.inl rfl)
  let t := projection N m (rightRegular h S) h.emptySet
  have T := projection_linear N ringS mS iz
  refine ⟨m,n,mm,mn,h.compose t k,p,Linear.compose h (module N mS ringS) T K,P,onto,fun z mz => (eqn z mz).trans ?_⟩
  constructor
  · rintro ⟨s,ms,e⟩
    let w := single (h:=h) m (S 1) h.emptySet s
    have mw := single_mem N mS iz ms
    have value : h.value t w=s := (projection_value N mw).trans ((single_value _ iz).trans (if_pos rfl))
    exact ⟨w,mw,(h.compose_value T.func mw).trans ((congrArg (h.value k) value).trans ((vk ms).trans e))⟩
  · rintro ⟨w,mw,e⟩
    have mem := h.value_mem T.func mw
    exact ⟨_,mem,(vk mem).symm.trans ((h.compose_value T.func mw).symm.trans e)⟩

end CoherentEnd.DirectSum
end
end Cotorsion.GBC.InternalModule
