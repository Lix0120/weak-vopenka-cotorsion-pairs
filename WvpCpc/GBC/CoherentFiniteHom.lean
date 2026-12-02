import WvpCpc.GBC.CoherentFinitePower

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G Y : Fields M}

namespace DirectSum
variable (N : NaturalNumbers h) {n : M}

/-- The S-linear isomorphism Hom(G,Y)ⁿ → Hom(G,Yⁿ) on the underlying functions. -/
theorem column_hom (ringR : RingAxioms h R) (A : RightModule h R G) (B : RightModule h R Y)
    (mn : r n N.set) :
    let S := ring (h:=h) R G
    let H := phi (h:=h) R G Y
    let P := fields N n R Y
    ∃ b, Linear h (S 0) (fields N n S H) (phi (h:=h) R G P) b ∧
      ∀ z, r z (carrier N n H) → h.value b z=column (h:=h) (G 0) n z := by
  let S := ring (h:=h) R G
  let H := phi (h:=h) R G Y
  let P := fields N n R Y
  let D := fields N n S H
  have mP := module N B ringR (I:=n)
  have mD := module N (phi_module A B) (ring_axioms A) (I:=n)
  have col {z : M} (mz : r z (D 0)) := column_linear N ringR A B mn (func N mz)
  obtain ⟨_,b,ft,ev,_⟩ := (column_class (h:=h) (G 0) n).onSet h (D 0)
  have fb : IsFunction r (D 0) (homsOf (h:=h) R G P) b :=
    h.IsFunction_of_values ft (fun z mz => (ev z mz).symm ▸ mem_homs.2 (col mz))
  refine ⟨b,⟨fb,?_,?_⟩,ev⟩
  · intro z mz w mw
    have mzw := h.bin_mem mD.add_func mz mw
    rw [ev _ mzw,ev z mz,ev w mw,show phi (h:=h) R G P 2=addition (h:=h) (G 0) (P 2) (homsOf (h:=h) R G P) from rfl,
      addition_eq (mem_homs.2 (col mz)) (mem_homs.2 (col mw))]
    have fs := sumMap_linear A mP (col mz) (col mw)
    apply h.function_ext (col mzw).func fs.func
    intro x mx
    have zmem := h.value_mem (col mz).func mx
    have wmem := h.value_mem (col mw).func mx
    rw [sumMap_value (P 2) mx]
    apply h.function_ext (func N (h.value_mem (col mzw).func mx)) (func N (h.bin_mem mP.add_func zmem wmem))
    intro i mi
    have zi := entry_mem N mz mi
    have wi := entry_mem N mw mi
    calc
      _ = h.bin (h.bin (D 2) z w) i x := column_value mx mi
      _ = h.value (h.bin (H 2) (h.value z i) (h.value w i)) x := congrArg (h.value · x) (addValue N mz mw mi)
      _ = h.value (sumMap (h:=h) (G 0) (Y 2) (h.value z i) (h.value w i)) x :=
        congrArg (h.value · x) (addition_eq zi wi)
      _ = h.bin (Y 2) (h.bin z i x) (h.bin w i x) := sumMap_value _ mx
      _ = _ := (congrArg₂ (h.bin (Y 2)) (column_value mx mi).symm (column_value mx mi).symm).trans (addValue N zmem wmem mi).symm
  · intro s ms z mz
    have msz := h.bin_mem mD.smul_func ms mz
    rw [ev _ msz,ev z mz,show phi (h:=h) R G P 3=action (h:=h) (S 0) (homsOf (h:=h) R G P) from rfl,
      action_eq ms (mem_homs.2 (col mz))]
    have L : Linear h (R 0) G G s := mem_homs.1 ms
    apply h.function_ext (col msz).func (h.compose_function L.func (col mz).func)
    intro x mx
    have sx := h.value_mem L.func mx
    rw [h.compose_value L.func mx]
    apply h.function_ext (func N (h.value_mem (col msz).func mx)) (func N (h.value_mem (col mz).func sx))
    intro i mi
    calc
      _ = h.bin (h.bin (D 3) s z) i x := column_value mx mi
      _ = h.value (h.bin (H 3) s (h.value z i)) x := congrArg (h.value · x) (smulValue N ms mz mi)
      _ = h.value (h.compose s (h.value z i)) x := congrArg (h.value · x) (action_eq ms (entry_mem N mz mi))
      _ = h.bin z i (h.value s x) := h.compose_value L.func mx
      _ = _ := (column_value sx mi).symm

/-- Φ(Yⁿ) ≅ Φ(Y)ⁿ for each finite n of the model. -/
theorem finite_power_iso (ringR : RingAxioms h R) (A : RightModule h R G) (B : RightModule h R Y)
    (mn : r n N.set) :
    let S := ring (h:=h) R G
    let D := fields N n S (phi (h:=h) R G Y)
    let H := phi (h:=h) R G (fields N n R Y)
    ∃ b, Linear h (S 0) D H b ∧ Injection h (D 0) (H 0) b ∧ Surjection h (D 0) (H 0) b := by
  obtain ⟨b,L,ev⟩ := column_hom N ringR A B mn
  refine ⟨b,L,⟨L.func,fun x mx y my e => ?_⟩,⟨L.func,fun q mq => ?_⟩⟩
  · have f {z : M} (mz : r z (carrier N n (phi (h:=h) R G Y))) :
        IsFunction r n (h.functions (G 0) (Y 0)) z :=
      h.IsFunction_of_values (func N mz) (fun i mi => h.mem_functions.2 (mem_homs.1 (entry_mem N mz mi)).func)
    exact column_injective (f mx) (f my) ((ev x mx).symm.trans (e.trans (ev y my)))
  · obtain ⟨z,fz,eqn⟩ := column_surjective N ringR A B mn (mem_homs.1 mq)
    have mz := (finite_carrier N (phi (h:=h) R G Y) mn).2 fz
    exact ⟨z,mz,(ev z mz).trans eqn⟩

end DirectSum
end
end Cotorsion.GBC.InternalModule.CoherentEnd
