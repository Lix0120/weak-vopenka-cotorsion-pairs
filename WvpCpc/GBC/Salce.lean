import WvpCpc.GBC.Approximations
import WvpCpc.GBC.SalceOperations

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M} {C : Fin 2 → Set M}

/-- Salce's lemma for internal modules in a model of GBC. -/
theorem special_preenvelope_of_precovers (ring : RingAxioms h R) (pair : IsPair h C R)
    (pre : ∀ X : Fields M, RightModule h R X → SpecialPrecover h C R X) {X I : Fields M}
    (hX : RightModule h R X) (hI : RightModule h R I) {f : M} (lin : Linear h (R 0) X I f)
    (inj : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value f x = h.value f y → x = y)
    (orth : ∀ V : Fields M, RightModule h R V → Orthogonal h C R V I) : SpecialPreenvelope h C R X := by
  obtain ⟨Q,p,hQ,ex⟩ := cokernel_exact ring hX hI lin inj
  obtain ⟨B,A,mB,mA,inB,inA,j,q,se⟩ := pre Q hQ
  have hA := (isModule_iff_rightModule h C R A).1 mA
  have hB := (isModule_iff_rightModule h C R B).1 mB
  obtain ⟨H,k,g,l,t,hH,sh,sv⟩ := pullback_sequences ring hB hA hQ hX hI ((shortExact_iff h C).1 se) ex
  have mH := (isModule_iff_rightModule h C R H).2 hH
  refine ⟨H,A,mH,mA,(pair.2 _ mH).2 ?_,inA,l,t,(shortExact_iff h C).2 sv⟩
  intro V mV vA
  have hV := (isModule_iff_rightModule h C R V).1 mV
  exact orthogonal_extension C ring hV hB hH hI sh ((pair.1 _ mV).1 vA _ mB inB) (orth _ hV)

/-- Splittings of the recursive towers give special precovers for all internal modules. -/
theorem special_precovers_of_split_towers (ring : RingAxioms h R) (hc : ∀ i, C i ∈ classes) (pair : IsPair h C R)
    (splits : ∀ (X : Fields M), RightModule h R X → ∀ (c : Diagram.Choices h C R) (G : Set M),
      Diagram.IsRecursion c (hc 0) X G → ∃ a, OrdinalIn r a ∧ HasSection h C R (Diagram.towerObject h G (h.successor a))
        (Diagram.towerObject h G a) (Diagram.towerMap h G a (h.successor a))) :
    ∀ X : Fields M, RightModule h R X → SpecialPrecover h C R X := by
  intro X hX
  obtain ⟨c,G,H⟩ := Diagram.ordinalTower (h:=h) C R hc ring ((evaluate_pair_iff h C R).2 pair) X
  have T : Diagram.IsRecursion c (hc 0) X G := ⟨H.1,H.2.1,H.2.2⟩
  exact T.special_precover_of_section ring pair hX (splits X hX c G T)

theorem complete_of_precovers (ring : RingAxioms h R) (pair : IsPair h C R)
    (pre : ∀ X : Fields M, RightModule h R X → SpecialPrecover h C R X)
    (emb : ∀ X : Fields M, RightModule h R X → ∃ I : Fields M, ∃ f : M, RightModule h R I ∧ Linear h (R 0) X I f ∧
      (∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value f x = h.value f y → x = y) ∧
      ∀ A : Fields M, RightModule h R A → Orthogonal h C R A I) :
    evaluate h C AlgebraFormula.complete (ringList R) (R 0) := by
  apply (evaluate_complete_iff h C R).2
  intro X mX
  have hX := (isModule_iff_rightModule h C R X).1 mX
  obtain ⟨I,f,hI,lin,inj,ort⟩ := emb X hX
  exact ⟨pre X hX,special_preenvelope_of_precovers ring pair pre hX hI lin inj ort⟩

end Cotorsion.GBC.InternalModule
