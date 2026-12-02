import WvpCpc.GBC.ExtensionMaps

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
namespace InternalModule.ExtensionAlong
def Spec (R : RingFields M) (B E A : Fields M) (j p : M) (C : Fields M) (t : M) (Y : Fields M) (q i d : M) :=
  QuotientModule (h:=h) R E (pushoutKernel h B C j t) Y q ∧ ExactSequence h (R 0) C Y A i d ∧
    (∀ b, r b (B 0) → h.value q (h.value j b) = h.value i (h.value t b)) ∧
    ∀ e, r e (E 0) → h.value d (h.value q e) = h.value p e

noncomputable def dataCode (Y : Fields M) (q i d : M) := h.opair (InternalModule.code h Y) (h.opair q (h.opair i d))

def Candidates (R : RingFields M) (B E A : Fields M) (j p : M) : Set M :=
  {z | ∃ (C : Fields M) (t : M) (Y : Fields M) (q i d : M),
    z = h.opair (h.opair (InternalModule.code h C) t) (dataCode h Y q i d) ∧ Spec h R B E A j p C t Y q i d}

theorem spec_iff (R : RingFields M) (B E A : Fields M) (j p : M) (C : Fields M) (t : M) (Y : Fields M) (q i d : M) :
    Spec h R B E A j p C t Y q i d ↔ RightModule h R Y ∧ Linear h (R 0) E Y q ∧
      (∀ y, r y (Y 0) → ∃ x, r x (E 0) ∧ h.value q x = y) ∧
      (∀ x, r x (E 0) → ∀ y, r y (E 0) → (h.value q x = h.value q y ↔ ∃ s, r s (B 0) ∧ h.value t s = C 1 ∧ x = h.bin (E 2) (h.value j s) y)) ∧
      ExactSequence h (R 0) C Y A i d ∧ (∀ b, r b (B 0) → h.value q (h.value j b) = h.value i (h.value t b)) ∧
      ∀ e, r e (E 0) → h.value d (h.value q e) = h.value p e := by
  have eqv (x y : M) : (∃ s, r s (pushoutKernel h B C j t) ∧ x = h.bin (E 2) s y) ↔
      ∃ b, r b (B 0) ∧ h.value t b = C 1 ∧ x = h.bin (E 2) (h.value j b) y := by
    simp [pushoutKernel,h.mem_image,mem_kernelCarrier h,and_assoc]
    exact ⟨fun ⟨_,⟨b,hb,e,rfl⟩,ex⟩ => ⟨b,hb,e,ex⟩,fun ⟨b,hb,e,ex⟩ => ⟨_,⟨b,hb,e,rfl⟩,ex⟩⟩
  constructor
  · rintro ⟨Q,ex,H,K⟩
    exact ⟨Q.module,Q.linear,Q.onto,fun x hx y hy => (Q.fibers x hx y hy).trans (eqv _ _),ex,H,K⟩
  · rintro ⟨M,L,O,Q,ex,H,K⟩
    exact ⟨⟨M,L,O,fun x hx y hy => (Q x hx y hy).trans (eqv _ _).symm⟩,ex,H,K⟩

end InternalModule.ExtensionAlong

namespace AlgebraFormula
open SetFormula InternalModule ExtensionAlong

private def along : SetFormula 0 :=
  let val (op x : ℕ) := Expr.app (var op) (var x)
  conjunction [
    moduleAt 24, linear.call ([var 0] ++ fields 9 ++ fields 24 ++ [var 28]),
    allIn 31 (var 24) (exIn 32 (var 9) (.eq (val 28 32) (var 31))),
    allIn 31 (var 9) (allIn 32 (var 9) (.iff (.eq (val 28 31) (val 28 32)) (exIn 33 (var 5)
      (.conj (.eq (val 23 33) (var 20)) (.eq (var 31) (bin (var 11) (val 17 33) (var 32))))))),
    shortExact.call ([var 0] ++ fields 19 ++ fields 24 ++ fields 13 ++ [var 29,var 30]),
    allIn 31 (var 5) (.eq (.app (var 28) (val 17 31)) (.app (var 29) (val 23 31))),
    allIn 31 (var 9) (.eq (.app (var 30) (val 28 31)) (val 18 31))]

private def candidate : SetFormula 0 := ex4 20 (.ex 24 (ex4 25 (.ex 29 (.ex 30 (.ex 31 (.conj
  (.eq (var 19) (.pair (.pair (moduleCode 20) (var 24)) (.pair (moduleCode 25) (.pair (var 29) (.pair (var 30) (var 31))))))
  (along.call (ringFields ++ fields 5 ++ fields 9 ++ fields 13 ++ [var 17,var 18] ++ fields 20 ++ [var 24] ++ fields 25 ++ [var 29,var 30,var 31]))))))))

private def four (ρ : ℕ → M) (i : ℕ) : Fields M := ![ρ i,ρ (i+1),ρ (i+2),ρ (i+3)]
private def five (ρ : ℕ → M) : RingFields M := ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4]
private theorem eta4 (X : Fields M) : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl
private theorem eta5 (R : RingFields M) : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl

private theorem interpret_along (ρ : ℕ → M) : along.interpret h Fin.elim0 ρ ↔
    Spec h (five ρ) (four ρ 5) (four ρ 9) (four ρ 13) (ρ 17) (ρ 18) (four ρ 19) (ρ 23) (four ρ 24) (ρ 28) (ρ 29) (ρ 30) := by
  rw [spec_iff]
  simp [along,conjunction,moduleAt,fields,ringFields,var,bin,SetFormula.exIn,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,
    SetTerm.interpret,Function.update,four,five,Model.bin]

set_option maxHeartbeats 1000000 in
private theorem interpret_alongCandidate (ρ : ℕ → M) : candidate.interpret h Fin.elim0 ρ ↔
    ρ 19 ∈ Candidates h (five ρ) (four ρ 5) (four ρ 9) (four ρ 13) (ρ 17) (ρ 18) := by
  simp [candidate,ex4,fields,ringFields,moduleCode,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,var,
    Function.update,interpret_along,Candidates,InternalModule.code,dataCode,four,five,-exists_and_left,-exists_and_right]
  constructor
  · rintro ⟨cv,cz,ca,cs,t,yv,yz,ya,ys,q,i,d,H⟩
    exact ⟨![cv,cz,ca,cs],t,![yv,yz,ya,ys],q,i,d,H⟩
  · rintro ⟨C,t,Y,q,i,d,he,hh⟩
    exact ⟨C 0,C 1,C 2,C 3,t,Y 0,Y 1,Y 2,Y 3,q,i,d,he,by simpa only [eta4] using hh⟩

theorem extensionAlong_mem (R : RingFields M) (B E A : Fields M) (j p : M) : Candidates h R B E A j p ∈ classes := by
  let v : Fin 19 → M := ![R 0,R 1,R 2,R 3,R 4,B 0,B 1,B 2,B 3,E 0,E 1,E 2,E 3,A 0,A 1,A 2,A 3,j,p]
  let σ : ℕ → Expr (Fin 20) := fun i => if hi : i < 19 then .var ((⟨i,hi⟩ : Fin 19).succ) else .var 0
  have H := SetFormula.comprehension h Fin.elim0 candidate σ v (fun i => Fin.elim0 i)
  have e : {z | candidate.interpret h Fin.elim0 (fun i => SetTerm.interpret h (σ i) (Fin.cons z v))} = Candidates h R B E A j p := by
    ext z
    refine (interpret_alongCandidate h _).trans ?_
    change (z ∈ Candidates h ![R 0,R 1,R 2,R 3,R 4] ![B 0,B 1,B 2,B 3] ![E 0,E 1,E 2,E 3] ![A 0,A 1,A 2,A 3] j p) ↔ _
    rw [eta5,eta4,eta4,eta4]
  exact e ▸ H

end AlgebraFormula

namespace InternalModule.ExtensionAlong
variable {h} {R : RingFields M} {B E A : Fields M} {j p : M}

/-- One internal class selects the pushed-out extension for every surjection out of B. -/
theorem choice (ring : RingAxioms h R) (hB : RightModule h R B) (hE : RightModule h R E) (hA : RightModule h R A)
    (seq : ExactSequence h (R 0) B E A j p) : ∃ F : M → M, h.ClassMap F ∧
      ∀ (C : Fields M) (t : M), RightModule h R C → Linear h (R 0) B C t →
        (∀ x, r x (C 0) → ∃ b, r b (B 0) ∧ h.value t b = x) →
          ∃ P : ExtensionAlong (h:=h) R B E A j p C t, F (h.opair (InternalModule.code h C) t) = dataCode h P.obj P.quotient P.inclusion P.projection := by
  obtain ⟨F,hF,ev⟩ := h.choiceMap (AlgebraFormula.extensionAlong_mem h R B E A j p)
  refine ⟨F,hF,fun C t hC lin onto => ?_⟩
  obtain ⟨Q⟩ := extensionAlong_exists ring hB hE hA hC seq lin onto
  have H := ev (h.opair (InternalModule.code h C) t) ⟨dataCode h Q.obj Q.quotient Q.inclusion Q.projection,(h.rel_iff _).2
    ⟨C,t,Q.obj,Q.quotient,Q.inclusion,Q.projection,rfl,Q.quotient_spec,Q.exact,Q.left_comm,Q.right_comm⟩⟩
  obtain ⟨C',t',Y,q,i,d,eq,qq,ee,lc,rc⟩ := (h.rel_iff _).1 H
  obtain ⟨ein,eout⟩ := h.opair_inj eq
  obtain ⟨eC,et⟩ := h.opair_inj ein
  obtain rfl := InternalModule.code_injective h eC
  subst t'
  exact ⟨⟨Y,q,i,d,qq,ee,lc,rc⟩,eout⟩

end InternalModule.ExtensionAlong
end Cotorsion.GBC
