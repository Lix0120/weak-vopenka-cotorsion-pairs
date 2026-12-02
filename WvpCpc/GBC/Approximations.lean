import WvpCpc.GBC.DualEklof

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

def SpecialPrecover (C : Fin 2 → Set M) (R : RingFields M) (X : Fields M) :=
  ∃ B A : Fields M, IsModule h C R B ∧ IsModule h C R A ∧ code h B ∈ C 1 ∧ code h A ∈ C 0 ∧ ∃ j p, ShortExact h C R B A X j p

def SpecialPreenvelope (C : Fin 2 → Set M) (R : RingFields M) (X : Fields M) :=
  ∃ B A : Fields M, IsModule h C R B ∧ IsModule h C R A ∧ code h B ∈ C 1 ∧ code h A ∈ C 0 ∧ ∃ j p, ShortExact h C R X B A j p

set_option maxHeartbeats 2000000 in
theorem interpret_complete_iff (C : Fin 2 → Set M) (ρ : ℕ → M) :
    AlgebraFormula.complete.interpret h C ρ ↔
      let R := ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4]
      ∀ X : Fields M, IsModule h C R X → SpecialPrecover h C R X ∧ SpecialPreenvelope h C R X := by
  simp [AlgebraFormula.complete,AlgebraFormula.all4,AlgebraFormula.ex4,AlgebraFormula.moduleAt,AlgebraFormula.fields,AlgebraFormula.ringFields,
    AlgebraFormula.conjunction,SetFormula.interpret,SetFormula.interpret_call,AlgebraFormula.moduleCode,AlgebraFormula.var,SetTerm.interpret,Function.update,
    SpecialPrecover,SpecialPreenvelope,ShortExact,IsModule,evaluate,toList,ringList,code,-exists_and_left,-exists_and_right]
  constructor
  · intro H X hx
    obtain ⟨⟨c,d,e,f,g,i,j,k,hl⟩,⟨c',d',e',f',g',i',j',k',hr⟩⟩ := H (X 0) (X 1) (X 2) (X 3) hx
    exact ⟨⟨![c,d,e,f],![g,i,j,k],hl⟩,⟨![c',d',e',f'],![g',i',j',k'],hr⟩⟩
  · intro H x z a s hx
    obtain ⟨⟨B,A,hl⟩,⟨D,V,hr⟩⟩ := H ![x,z,a,s] hx
    exact ⟨⟨B 0,B 1,B 2,B 3,A 0,A 1,A 2,A 3,hl⟩,⟨D 0,D 1,D 2,D 3,V 0,V 1,V 2,V 3,hr⟩⟩


theorem evaluate_complete_iff (C : Fin 2 → Set M) (R : RingFields M) :
    evaluate h C AlgebraFormula.complete (ringList R) (R 0) ↔
      ∀ X : Fields M, IsModule h C R X → SpecialPrecover h C R X ∧ SpecialPreenvelope h C R X := by
  have eq : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl
  have H := interpret_complete_iff h C (fun i => (ringList R)[i]?.getD (R 0))
  change _ ↔ ∀ X, IsModule h C ![R 0,R 1,R 2,R 3,R 4] X → SpecialPrecover h C _ X ∧ SpecialPreenvelope h C _ X at H
  rw [eq] at H
  exact H

namespace Diagram.IsRecursion
variable {h} {C : Fin 2 → Set M} {R : RingFields M} {X : Fields M} {c : Choices h C R} {hc : C 0 ∈ classes} {G : Set M}
variable (T : IsRecursion c hc X G)

include T
/-- A split successor gives a special precover of the initial module of the tower. -/
theorem special_precover_of_section (ring : RingAxioms h R) (pair : IsPair h C R) (hX : RightModule h R X)
    (sec : ∃ a, OrdinalIn r a ∧ HasSection h C R (towerObject h G (h.successor a)) (towerObject h G a) (towerMap h G a (h.successor a))) :
    SpecialPrecover h C R X := by
  obtain ⟨η,oη,ha,min,hK,sh⟩ := T.first_left_of_section ring hX sec
  have hA := (isModule_iff_rightModule h C R _).2 (T.module hX oη)
  refine ⟨stageKernel h R G X η,towerObject h G η,hK,hA,(pair.2 _ hK).2 ?_,ha,_,_,sh⟩
  intro V mV inA
  have step := T.cofiltration_step ring hX oη min V ((pair.1 V mV).1 inA)
  exact (T.kernelCofiltration ring hX oη).orthogonal C ring ((isModule_iff_rightModule h C R V).1 mV) step

end Diagram.IsRecursion
end Cotorsion.GBC.InternalModule


namespace Cotorsion.GBC
open InverseSystem.Material InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

theorem cpcSentence_iff (C : Fin 2 → Set M) : cpcSentence.realize r C Fin.elim0 ↔
    ∀ R : RingFields M, RingAxioms h R → IsPair h C R → ∀ X, IsModule h C R X → SpecialPrecover h C R X ∧ SpecialPreenvelope h C R X := by
  change (∀ x : M, (AlgebraFormula.cpc.compile _).realize r C (Fin.cons x Fin.elim0)) ↔ _
  simp only [SetFormula.realize_compile h]
  simp [AlgebraFormula.cpc,SetFormula.interpret,Function.update,InternalModule.interpret_pair_iff,InternalModule.interpret_complete_iff]
  have eta (R : RingFields M) : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl
  constructor
  · intro H R
    simpa only [eta] using H h.emptySet (R 0) (R 1) (R 2) (R 3) (R 4)
  · intro H _ r z o a m
    exact H ![r,z,o,a,m]

/-- The CPC sentence in terms of classes of modules and internal approximation sequences. -/
theorem satisfiesCPC_internal_iff : SatisfiesCPC r classes ↔ ∀ C : Fin 2 → Set M, (∀ i, C i ∈ classes) →
    ∀ R : RingFields M, RingAxioms h R → IsPair h C R → ∀ X, IsModule h C R X → SpecialPrecover h C R X ∧ SpecialPreenvelope h C R X := by
  constructor
  · intro S C hc
    have e : ![C 0,C 1] = C := by funext i; fin_cases i <;> rfl
    exact (cpcSentence_iff h C).1 (e ▸ S _ (hc 0) _ (hc 1))
  · intro S A hA B hB
    exact (cpcSentence_iff h ![A,B]).2 (S _ (fun i => by fin_cases i <;> assumption))

end Cotorsion.GBC
