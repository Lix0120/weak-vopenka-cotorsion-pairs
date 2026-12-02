import WvpCpc.GBC.LimitCone

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

namespace InternalModule.Diagram
variable (h : Model r classes) (D : Diagram M)
noncomputable def code := h.opair D.I (h.opair D.U (h.opair D.Z (h.opair D.A (h.opair D.S (h.opair D.E D.P)))))

def Factors (R : RingFields M) (X Y : Fields M) (F π g : M) := Linear h (R 0) X Y g ∧
  ∀ i, r i D.I → ∀ x, r x (X 0) → h.value (h.value π i) (h.value g x) = h.value (h.value F i) x

def IsLimit (C : Fin 2 → Set M) (R : RingFields M) (Y : Fields M) (π : M) :=
  IsModule h C R Y ∧ D.IsCone h R Y π ∧
    ∀ X : Fields M, IsModule h C R X → ∀ F, D.IsCone h R X F → ∃! g, D.Factors h R X Y F π g

def LimitCones (C : Fin 2 → Set M) (R : RingFields M) : Set M :=
  {z | ∃ (B : Diagram M) (Y : Fields M) (π : M), z = h.opair (B.code h) (h.opair (InternalModule.code h Y) π) ∧ B.IsLimit h C R Y π}
end InternalModule.Diagram

namespace AlgebraFormula
open SetFormula InternalModule InternalModule.Diagram
variable {k : ℕ}

private def variables7 (i : ℕ) := [var i,var (i+1),var (i+2),var (i+3),var (i+4),var (i+5),var (i+6)]
private def diagramAt (i : ℕ) : Expr ℕ :=
  .pair (var i) (.pair (var (i+1)) (.pair (var (i+2)) (.pair (var (i+3)) (.pair (var (i+4)) (.pair (var (i+5)) (var (i+6)))))))

/-- A module cone with parameters R, the diagram, the cone vertex, and the legs. -/
def cone : SetFormula k :=
  let f (i : ℕ) := Expr.app (var 12) (var i)
  let D (i : ℕ) := [Expr.app (var 2) (var i),Expr.app (var 3) (var i),Expr.app (var 4) (var i),Expr.app (var 5) (var i)]
  .conj (allIn 13 (var 1) (linear.call ([var 0] ++ fields 8 ++ D 13 ++ [f 13])))
    (allIn 13 (var 1) (allIn 14 (var 1) (.imp (.mem (.pair (var 13) (var 14)) (var 6))
      (allIn 15 (var 8) (.eq (.app (.app (var 7) (.pair (var 13) (var 14))) (.app (f 14) (var 15))) (.app (f 13) (var 15)))))))

/-- The factorization of a cone through a linear map. -/
def factors : SetFormula k := .conj (linear.call ([var 0] ++ fields 2 ++ fields 6 ++ [var 12]))
  (allIn 13 (var 1) (allIn 14 (var 2) (.eq (.app (.app (var 11) (var 13)) (.app (var 12) (var 14))) (.app (.app (var 10) (var 13)) (var 14)))))

/-- Fields 0–4 code the ring, 5–11 the diagram, 12–15 the limit module, and 16 its projections. -/
def limit : SetFormula k :=
  let diagram := variables7 5
  let c (i f : ℕ) := cone.call ([var 0] ++ diagram ++ fields i ++ [var f])
  let fac (g : ℕ) := factors.call ([var 0,var 5] ++ fields 17 ++ fields 12 ++ [var 21,var 16,var g])
  .conj (moduleAt 12) (.conj (c 12 16) (all4 17 (.imp (moduleAt 17) (.all 21 (.imp (c 17 21)
    (.ex 22 (.conj (fac 22) (.all 23 (.imp (fac 23) (.eq (var 23) (var 22)))))))))))

private def ex7 (i : ℕ) (p : SetFormula k) := ex4 i (.ex (i+4) (.ex (i+5) (.ex (i+6) p)))

def limitCandidate : SetFormula 2 :=
  ex7 6 (ex4 13 (.ex 17 (.conj (.eq (var 5) (.pair (diagramAt 6) (.pair (moduleCode 13) (var 17))))
    (limit.call (ringFields ++ variables7 6 ++ fields 13 ++ [var 17])))))

private def four (ρ : ℕ → M) (i : ℕ) : Fields M := ![ρ i,ρ (i+1),ρ (i+2),ρ (i+3)]
private def five (ρ : ℕ → M) : RingFields M := ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4]
private def seven (ρ : ℕ → M) (i : ℕ) : Diagram M := ⟨ρ i,ρ (i+1),ρ (i+2),ρ (i+3),ρ (i+4),ρ (i+5),ρ (i+6)⟩
private theorem eta4 (X : Fields M) : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl
private theorem eta5 (R : RingFields M) : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl
variable (h : Model r classes) (C : Fin 2 → Set M)

private theorem interpret_cone (ρ : ℕ → M) :
    cone.interpret h C ρ ↔ (seven ρ 1).IsCone h (fun _ => ρ 0) (four ρ 8) (ρ 12) := by
  simp [cone,fields,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,var,Function.update,
    seven,four,Diagram.IsCone,Diagram.stage,Diagram.transition]

private theorem interpret_factors (ρ : ℕ → M) :
    factors.interpret h C ρ ↔ Linear h (ρ 0) (four ρ 2) (four ρ 6) (ρ 12) ∧
    ∀ i, r i (ρ 1) → ∀ x, r x (ρ 2) → h.value (h.value (ρ 11) i) (h.value (ρ 12) x) = h.value (h.value (ρ 10) i) x := by
  simp [factors,fields,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,var,Function.update,four]

set_option maxHeartbeats 1400000 in
private theorem interpret_limit (ρ : ℕ → M) :
    limit.interpret h C ρ ↔ (seven ρ 5).IsLimit h C (five ρ) (four ρ 12) (ρ 16) := by
  simp [limit,variables7,fields,ringFields,all4,moduleAt,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,var,Function.update,
    interpret_cone,interpret_factors,seven,four,five,Diagram.IsLimit,IsModule,evaluate,ringList,toList,Diagram.Factors,ExistsUnique,Diagram.IsCone]
  intro _ _ _
  constructor
  · intro H X hx F hl eh
    simpa only [eta4] using H (X 0) (X 1) (X 2) (X 3) hx F (by simpa only [eta4] using hl) eh
  · intro H x z a s
    exact H ![x,z,a,s]

private theorem interpret_candidate (ρ : ℕ → M) :
    limitCandidate.interpret h C ρ ↔ ρ 5 ∈ LimitCones h C (five ρ) := by
  simp [limitCandidate,ex7,ex4,variables7,fields,ringFields,diagramAt,moduleCode,SetFormula.interpret,SetFormula.interpret_call,
    SetTerm.interpret,var,Function.update,interpret_limit,LimitCones,Diagram.code,InternalModule.code,seven,four,five,-exists_and_left,-exists_and_right]
  constructor
  · rintro ⟨i,u,z,a,s,e,p,x,y,b,t,π,H⟩
    exact ⟨⟨i,u,z,a,s,e,p⟩,![x,y,b,t],π,H⟩
  · rintro ⟨D,X,π,H⟩
    have H' := H
    rw [← eta4 X] at H'
    exact ⟨D.I,D.U,D.Z,D.A,D.S,D.E,D.P,X 0,X 1,X 2,X 3,π,H'⟩

theorem limitCones_mem (R : RingFields M) (hC : ∀ i, C i ∈ classes) : LimitCones h C R ∈ classes := by
  let σ : ℕ → Expr (Fin 6) := fun i => .var (match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 0)
  have H := SetFormula.comprehension h C limitCandidate σ R hC
  have e : {z | limitCandidate.interpret h C (fun i => SetTerm.interpret h (σ i) (Fin.cons z R))} = LimitCones h C R := by
    ext z
    refine (interpret_candidate h C _).trans ?_
    change (z ∈ LimitCones h C ![R 0,R 1,R 2,R 3,R 4]) ↔ _
    rw [eta5]
  exact e ▸ H

end AlgebraFormula

namespace InternalModule.Diagram
variable (h : Model r classes) (C : Fin 2 → Set M) (R : RingFields M)

/-- A class choice of a limit cone for each set-indexed diagram of right modules in the model. -/
theorem limit_choice (hC : ∀ i, C i ∈ classes) (ring : RingAxioms h R) :
    ∃ G ∈ classes, G ⊆ LimitCones h C R ∧ ∀ D : Diagram M, D.WellFormed h R → ∃! t, Rel r G (D.code h) t := by
  obtain ⟨G,hG,sub,sel⟩ := h.class_uniformization (AlgebraFormula.limitCones_mem h C R hC)
  refine ⟨G,hG,sub,fun D d => sel _ ?_⟩
  obtain ⟨Y,π,hy⟩ := exists_limit C ring d
  exact ⟨h.opair (InternalModule.code h Y) π,(h.rel_iff _).2 ⟨D,Y,π,rfl,hy⟩⟩

end InternalModule.Diagram
end Cotorsion.GBC
