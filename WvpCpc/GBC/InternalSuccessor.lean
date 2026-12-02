import WvpCpc.GBC.CPCFormula

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
namespace SetFormula

theorem interpret_call (h : Model r classes) {k : ℕ} (K : Fin k → Set M) (p : SetFormula k)
    (args : List (Expr ℕ)) (ρ : ℕ → M) :
    (p.call args).interpret h K ρ ↔ p.interpret h K (fun i => (args.map (fun t => SetTerm.interpret h t ρ))[i]?.getD (ρ 0)) := by
  unfold call
  simp only [interpret]
  have e : (fun i : ℕ => SetTerm.interpret h (args[i]?.getD (.var 0)) ρ) =
      fun i => (args.map (fun t => SetTerm.interpret h t ρ))[i]?.getD (ρ 0) := by
    funext i
    rw [List.getElem?_map]
    cases args[i]? <;> rfl
  rw [e]

end SetFormula

namespace InternalModule
noncomputable section
open AlgebraFormula

abbrev RingFields (M : Type u) := Fin 5 → M
abbrev Fields (M : Type u) := Fin 4 → M

def ringList (R : RingFields M) := [R 0,R 1,R 2,R 3,R 4]
def toList (X : Fields M) := [X 0,X 1,X 2,X 3]
def code (h : Model r classes) (X : Fields M) := h.opair (h.opair (X 0) (X 1)) (h.opair (X 2) (X 3))

def evaluate (h : Model r classes) (C : Fin 2 → Set M) (p : SetFormula 2) (args : List M) (d : M) :=
  p.interpret h C (fun i => args[i]?.getD d)

variable (h : Model r classes) (C : Fin 2 → Set M) (R : RingFields M)

def IsModule (X : Fields M) := evaluate h C rightModule (ringList R ++ toList X) (R 0)
def ShortExact (X Y Z : Fields M) (j p : M) :=
  evaluate h C shortExact ([R 0] ++ toList X ++ toList Y ++ toList Z ++ [j,p]) (R 0)
def HasSection (Y Z : Fields M) (p : M) := evaluate h C hasSection ([R 0] ++ toList Y ++ toList Z ++ [p]) (R 0)
def Orthogonal (X Y : Fields M) := ∀ E : Fields M, IsModule h C R E → ∀ j p, ShortExact h C R Y E X j p → HasSection h C R E X p

def IsPair :=
  (∀ X : Fields M, IsModule h C R X → (code h X ∈ C 0 ↔ ∀ Y, IsModule h C R Y → code h Y ∈ C 1 → Orthogonal h C R X Y)) ∧
  (∀ Y : Fields M, IsModule h C R Y → (code h Y ∈ C 1 ↔ ∀ X, IsModule h C R X → code h X ∈ C 0 → Orthogonal h C R X Y))

def extensionCode (K E : Fields M) (j p : M) := h.opair (code h K) (h.opair (code h E) (h.opair j p))

def Extensions : Set M := {z | ∃ (X K E : Fields M) (j p : M), z = h.opair (code h X) (extensionCode h K E j p) ∧
  IsModule h C R X ∧ IsModule h C R K ∧ IsModule h C R E ∧ code h K ∈ C 1 ∧ ShortExact h C R K E X j p ∧ ¬ HasSection h C R E X p}

private def four (ρ : ℕ → M) (i : ℕ) : Fields M := ![ρ i,ρ (i+1),ρ (i+2),ρ (i+3)]
private def five (ρ : ℕ → M) : RingFields M := ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4]

private theorem four_eta (X : Fields M) : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl
private theorem five_eta (R : RingFields M) : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl

private theorem interpret_orthogonal (ρ : ℕ → M) : AlgebraFormula.orthogonal.interpret h C ρ ↔
    Orthogonal h C (five ρ) (four ρ 5) (four ρ 9) := by
  simp [AlgebraFormula.orthogonal,all4,moduleAt,fields,ringFields,SetFormula.interpret,SetFormula.interpret_call,
    var,SetTerm.interpret,Function.update,Orthogonal,IsModule,ShortExact,HasSection,evaluate,ringList,toList,five,four]
  constructor
  · intro H E
    exact H (E 0) (E 1) (E 2) (E 3)
  · exact fun H x z a s => H ![x,z,a,s]

private theorem interpret_pair (ρ : ℕ → M) : AlgebraFormula.pair.interpret h C ρ ↔ IsPair h C (five ρ) := by
  simp [AlgebraFormula.pair,all4,moduleAt,fields,ringFields,SetFormula.interpret,SetFormula.interpret_call,
    moduleCode,var,SetTerm.interpret,Function.update,interpret_orthogonal,IsPair,IsModule,evaluate,ringList,toList,five,four,code]
  constructor
  · rintro ⟨hl,hr⟩
    constructor
    · intro X hx
      refine (hl (X 0) (X 1) (X 2) (X 3) hx).trans ⟨?_,?_⟩
      · intro H Y hy hb
        simpa only [four_eta] using H (Y 0) (Y 1) (Y 2) (Y 3) hy hb
      · intro H y u b t hy hb
        simpa only [four_eta] using H ![y,u,b,t] hy hb
    · intro Y hy
      refine (hr (Y 0) (Y 1) (Y 2) (Y 3) hy).trans ⟨?_,?_⟩
      · intro H X hx ha
        simpa only [four_eta] using H (X 0) (X 1) (X 2) (X 3) hx ha
      · intro H x z a s hx ha
        simpa only [four_eta] using H ![x,z,a,s] hx ha
  · rintro ⟨hl,hr⟩
    constructor
    · intro x z a s hx
      refine (hl ![x,z,a,s] hx).trans ⟨?_,?_⟩
      · exact fun H y u b t => H ![y,u,b,t]
      · intro H Y hy hb
        simpa only [four_eta] using H (Y 0) (Y 1) (Y 2) (Y 3) hy hb
    · intro y u b t hy
      refine (hr ![y,u,b,t] hy).trans ⟨?_,?_⟩
      · exact fun H x z a s => H ![x,z,a,s]
      · intro H X hx ha
        simpa only [four_eta] using H (X 0) (X 1) (X 2) (X 3) hx ha

theorem interpret_pair_iff (ρ : ℕ → M) : AlgebraFormula.pair.interpret h C ρ ↔ IsPair h C ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4] :=
  interpret_pair h C ρ

theorem evaluate_pair_iff : evaluate h C AlgebraFormula.pair (ringList R) (R 0) ↔ IsPair h C R := by
  have H := interpret_pair h C (fun i => (ringList R)[i]?.getD (R 0))
  change _ ↔ IsPair h C ![R 0,R 1,R 2,R 3,R 4] at H
  simpa only [five_eta] using H

private theorem interpret_extension (ρ : ℕ → M) : (extensionFormula 1).interpret h C ρ ↔ ρ 5 ∈ Extensions h C (five ρ) := by
  simp [extensionFormula,ex4,conjunction,SetFormula.interpret,SetFormula.interpret_call,moduleCode,fields,var,SetTerm.interpret,Function.update,
    Extensions,IsModule,ShortExact,HasSection,evaluate,ringList,toList,five,code,extensionCode,-exists_and_left,-exists_and_right]
  constructor
  · rintro ⟨x,z,a,s,k,kz,ka,ks,e,ez,ea,es,j,p,he⟩
    exact ⟨![x,z,a,s],![k,kz,ka,ks],![e,ez,ea,es],j,p,he⟩
  · rintro ⟨X,K,E,j,p,he⟩
    exact ⟨X 0,X 1,X 2,X 3,K 0,K 1,K 2,K 3,E 0,E 1,E 2,E 3,j,p,he⟩

/-- The class of candidate nonsplit extensions from Corollary 1.2 in any GBC model. -/
theorem extensions_mem (hC : ∀ i, C i ∈ classes) : Extensions h C R ∈ classes := by
  let σ : ℕ → Expr (Fin 6) := fun n => .var (match n with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 0)
  have H := SetFormula.comprehension h C (extensionFormula 1) σ R hC
  have e : {x | (extensionFormula 1).interpret h C (fun i => SetTerm.interpret h (σ i) (Fin.cons x R))} = Extensions h C R := by
    ext x
    refine (interpret_extension h C _).trans ?_
    change (x ∈ Extensions h C ![R 0,R 1,R 2,R 3,R 4]) ↔ _
    rw [five_eta]
  exact e ▸ H

/-- The successor choice in an arbitrary GBC model, under the elementary cotorsion-pair formula. -/
theorem nonsplitExtension_choice (hC : ∀ i, C i ∈ classes)
    (hp : evaluate h C AlgebraFormula.pair (ringList R) (R 0)) :
    ∃ G ∈ classes, G ⊆ Extensions h C R ∧ ∀ X : Fields M, IsModule h C R X →
      code h X ∉ C 0 → ∃! t, Rel r G (code h X) t := by
  classical
  have hp' := (interpret_pair h C _).1 hp
  change IsPair h C ![R 0,R 1,R 2,R 3,R 4] at hp'
  rw [five_eta] at hp'
  obtain ⟨G,hG,sub,choose⟩ := h.class_uniformization (extensions_mem h C R hC)
  refine ⟨G,hG,sub,fun X hX hx => choose _ ?_⟩
  have fail := mt (hp'.1 X hX).2 hx
  simp only [Orthogonal,not_forall] at fail
  obtain ⟨K,hK,hBK,E,hE,j,p,he,hn⟩ := fail
  exact ⟨_,(h.rel_iff _).2 ⟨X,K,E,j,p,rfl,hX,hK,hE,hBK,he,hn⟩⟩

end
end InternalModule
end Cotorsion.GBC
