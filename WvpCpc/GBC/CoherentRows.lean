import WvpCpc.GBC.CoherentFiniteHom
import WvpCpc.GBC.CoherentEndRegular

namespace Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable (N : NaturalNumbers h) {R : RingFields M} {G X : Fields M} {n : M}

theorem free_hom_ext (hr : RingAxioms h R) (mX : RightModule h R X) {p q : M}
    (P : Linear h (R 0) (fields N n R (rightRegular h R)) X p)
    (Q : Linear h (R 0) (fields N n R (rightRegular h R)) X q)
    (eqn : ∀ i, r i n → h.value p (single (h:=h) n (R 1) i (R 2))=h.value q (single (h:=h) n (R 1) i (R 2))) :
    p=q := by
  let U := rightRegular h R
  have A := rightRegular_module h hr
  have J {i : M} (mi : r i n) := inclusion_linear N hr A mi
  let cm := h.classMap_compose (inclusion_class (h:=h) n U) (h.classMap_const p)
  obtain ⟨_,f,ft,ev,_⟩ := cm.onSet h n
  have ff : IsFunction r n (homsOf (h:=h) R U X) f := h.IsFunction_of_values ft (fun i mi =>
    (ev i mi).symm ▸ mem_homs.2 (Linear.compose h A (J mi) P))
  apply (existsUnique_lift N hr A mX ff).unique ⟨P,fun i mi => (ev i mi).symm⟩
  refine ⟨Q,fun i mi => Eq.trans ?_ (ev i mi).symm⟩
  have qp := Linear.compose h A (J mi) Q
  have pp := Linear.compose h A (J mi) P
  apply (rightRegular_hom h hr mX (h.value_mem pp.func hr.one_mem)).unique _ ⟨pp,rfl⟩
  refine ⟨qp,?_⟩
  rw [h.compose_value (J mi).func hr.one_mem,h.compose_value (J mi).func hr.one_mem,inclusion_value (U:=U) hr.one_mem]
  exact (eqn i mi).symm

theorem column_basis (ringR : RingAxioms h R) (mG : RightModule h R G) (mn : r n N.set) {i : M} (mi : r i n) :
    let S := ring (h:=h) R G
    column (h:=h) (G 0) n (single (h:=h) n (S 1) i (S 2))=inclusion (h:=h) n G i := by
  classical
  let S := ring (h:=h) R G
  have ringS := ring_axioms mG
  have v := single_mem N (rightRegular_module h ringS) mi ringS.one_mem
  have L := column_linear N ringR mG mG mn (func N v)
  have J := inclusion_linear N ringR mG mi
  apply h.function_ext L.func J.func
  intro x mx
  rw [inclusion_value mx]
  apply h.function_ext (func N (h.value_mem L.func mx)) (func N (single_mem N mG mi mx))
  intro j mj
  change h.bin (column (h:=h) (G 0) n (single (h:=h) n (S 1) i (S 2))) x j=_
  rw [column_value mx mj]
  change h.value (h.value (single (h:=h) n (S 1) i (S 2)) j) x=_
  rw [single_value _ mj,single_value _ mj]
  split_ifs
  · exact h.identity_value mx
  · exact constantMap_value h _ mx

/-- Each S-linear row Sⁿ → S is postcomposition by an R-linear row Gⁿ → G. -/
theorem represents_row (ringR : RingAxioms h R) (mG : RightModule h R G) (mn : r n N.set) {p : M}
    (P : Linear h (ring (h:=h) R G 0)
      (fields N n (ring (h:=h) R G) (rightRegular h (ring (h:=h) R G))) (rightRegular h (ring (h:=h) R G)) p) :
    ∃ f, Linear h (R 0) (fields N n R G) G f ∧
      ∀ z, r z (carrier N n (rightRegular h (ring (h:=h) R G))) → h.value p z=h.compose (column (h:=h) (G 0) n z) f := by
  let S := ring (h:=h) R G
  let U := rightRegular h S
  let D := fields N n S U
  let V := fields N n R G
  have ringS := ring_axioms mG
  have mU := rightRegular_module h ringS
  have mV := module N mG ringR (I:=n)
  let gen := single_class (S 1) (h.classMap_const n) h.classMap_id (h.classMap_const (S 2))
  obtain ⟨_,a,ft,ev,_⟩ := ((h.classMap_const p).apply h gen).onSet h n
  have va (i : M) (mi : r i n) : h.value a i=h.value p (single (h:=h) n (S 1) i (S 2)) := ev i mi
  have fa : IsFunction r n (endSet (h:=h) R G) a := h.IsFunction_of_values ft (fun i mi =>
    (va i mi).symm ▸ h.value_mem P.func (single_mem N mU mi ringS.one_mem))
  obtain ⟨f,⟨F,on_i⟩,_⟩ := existsUnique_lift N ringR mG mG fa
  obtain ⟨b,B,eb⟩ := column_hom N ringR mG mG mn
  rw [phi_self mG] at B eb
  have T := post_linear mG mV mG F
  rw [phi_self mG] at T
  have C := Linear.compose h (module N mU ringS) B T
  have eval {z : M} (mz : r z (D 0)) :
      h.value (h.compose b (post (h:=h) R G V f)) z=h.compose (column (h:=h) (G 0) n z) f :=
    (h.compose_value B.func mz).trans ((post_value (mem_homs.1 (h.value_mem B.func mz))).trans (congrArg (h.compose · f) (eb z mz)))
  have eqn := free_hom_ext N ringS mU P C (fun i mi =>
    (va i mi).symm.trans ((on_i i mi).symm.trans
      ((congrArg (h.compose · f) (column_basis N ringR mG mn mi).symm).trans
        (eval (single_mem N mU mi ringS.one_mem)).symm)))
  exact ⟨f,F,fun z mz => (congrArg (h.value · z) eqn).trans (eval mz)⟩

end
end Cotorsion.GBC.InternalModule.CoherentEnd.DirectSum
