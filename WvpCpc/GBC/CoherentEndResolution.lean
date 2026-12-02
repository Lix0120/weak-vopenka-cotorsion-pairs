import WvpCpc.GBC.CoherentEndPresentation
import WvpCpc.GBC.CoherentEndRegular

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G J X Y : Fields M}

/-- The resolution of Φ(k̲) in Corollary A.1. -/
theorem resolution_of_summand (N : NaturalNumbers h) (ring : RingAxioms h R) (mJ : RightModule h R J)
    (mX : RightModule h R X) (mY : RightModule h R Y) (P : Product (h:=h) R (rightRegular h R) J)
    {j p a b : M} (E : ExactSequence h (R 0) J X Y j p)
    (incl : Linear h (R 0) X (rightRegular h R) a) (proj : Linear h (R 0) (rightRegular h R) X b)
    (split : h.compose a b=h.identity (X 0))
    (zero : ∀ f, Linear h (R 0) J Y f → ∀ x, r x (J 0) → h.value f x=Y 1)
    {I f : M} (inf : Injection h N.set I f) :
    let G := DirectSum.fields N I R P.obj
    let S := CoherentEnd.ring (h:=h) R G
    ∃ l q, ExactSequence h (S 0) (rightRegular h S) (rightRegular h S) (phi (h:=h) R G Y) l q := by
  let G := DirectSum.fields N I R P.obj
  have mG := DirectSum.module N P.module ring (I:=I)
  obtain ⟨l,q,GG⟩ := stabilized_sequence N ring mJ mX P E incl proj split inf
  let S := CoherentEnd.ring (h:=h) R G
  have onto := post_surjective N ring P mJ mG mY zero GG.right ⟨GG.right.func,GG.surjective⟩ I
  have exact := phi_exact mG mG mG mY GG onto
  let P (Z : Fields M) := ExactSequence h (S 0) Z Z (phi (h:=h) R G Y) (post (h:=h) R G G l) (post (h:=h) R G G q)
  exact ⟨_,_,Eq.mp (congrArg P (phi_self mG)) exact⟩

theorem cyclic_of_resolution {S : RingFields M} {T : Fields M} (ring : RingAxioms h S) {l q : M}
    (E : ExactSequence h (S 0) (rightRegular h S) (rightRegular h S) T l q) :
    ∃ y, r y (T 0) ∧ ∀ x, r x (T 0) → ∃ s, r s (S 0) ∧ h.bin (T 3) s y=x := by
  refine ⟨_,h.value_mem E.right.func ring.one_mem,fun x mx => ?_⟩
  obtain ⟨s,ms,eq⟩ := E.surjective x mx
  exact ⟨s,ms,(rightRegular_hom_value h ring E.right ms).symm.trans eq⟩

end
end Cotorsion.GBC.InternalModule.CoherentEnd
