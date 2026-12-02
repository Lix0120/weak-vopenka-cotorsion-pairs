import WvpCpc.GBC.AlgebraFormulas

namespace Cotorsion.GBC
open InverseSystem.Material
universe u

/-- The set code of a short exact sequence ending at X. -/
def extensionCode (K E : ModuleCode.{u}) (j p : ZFSet.{u}) := ZFSet.pair K.code (ZFSet.pair E.code (ZFSet.pair j p))

/-- The possible nonsplit extensions in the successor step of Corollary 1.2. -/
def nonsplitExtensions (R : RingCode.{u}) (B : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {z | ∃ (X K E : ModuleCode.{u}) (j p : ZFSet.{u}), z = ZFSet.pair X.code (extensionCode K E j p) ∧
    ModuleCode.RightAxioms R X ∧ ModuleCode.RightAxioms R K ∧ ModuleCode.RightAxioms R E ∧ K.code ∈ B ∧
    ModuleCode.ShortExact R.carrier K E X j p ∧ ¬ ModuleCode.HasSection R.carrier E X p}

namespace AlgebraFormula
open SetFormula
/-- Variables 0–4 are the ring fields, and variable 5 is the ordered pair of the module and the extension. -/
def extensionFormula {k : ℕ} (B : Fin k) : SetFormula k :=
  let ring := [var 0,var 1,var 2,var 3,var 4]
  let X := fields 6
  let K := fields 10
  let E := fields 14
  let code := Expr.pair (moduleCode 10) (.pair (moduleCode 14) (.pair (var 18) (var 19)))
  ex4 6 (ex4 10 (ex4 14 (.ex 18 (.ex 19 (conjunction [
    .eq (var 5) (.pair (moduleCode 6) code),
    rightModule.call (ring ++ X), rightModule.call (ring ++ K), rightModule.call (ring ++ E),
    .pred B (moduleCode 10), shortExact.call ([var 0] ++ K ++ E ++ X ++ [var 18,var 19]),
    .imp (hasSection.call ([var 0] ++ E ++ X ++ [var 19])) .falsum])))))

private theorem holds_extension (B : Set ZFSet.{u}) (ρ : ℕ → ZFSet.{u}) :
    SetFormula.holds (fun _ : Fin 1 => B) (extensionFormula 0) ρ ↔
      ρ 5 ∈ nonsplitExtensions ⟨ρ 0,ρ 1,ρ 2,ρ 3,ρ 4⟩ B := by
  simp [extensionFormula,ex4,conjunction,SetFormula.holds,SetFormula.call,moduleCode,fields,var,Expr.eval,Function.update]
  constructor
  · rintro ⟨x,z,a,s,k,kz,ka,ks,e,ez,ea,es,j,p,he⟩
    exact ⟨⟨x,z,a,s⟩,⟨k,kz,ka,ks⟩,⟨e,ez,ea,es⟩,j,p,he⟩
  · rintro ⟨⟨x,z,a,s⟩,⟨k,kz,ka,ks⟩,⟨e,ez,ea,es⟩,j,p,he⟩
    exact ⟨x,z,a,s,k,kz,ka,ks,e,ez,ea,es,j,p,he⟩

end AlgebraFormula

/-- The candidate nonsplit extensions form an internal class for each class parameter B. -/
theorem nonsplitExtensions_mem {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes)
    (R : RingCode.{u}) {B : Set ZFSet.{u}} (hB : B ∈ classes) : nonsplitExtensions R B ∈ classes := by
  let σ : ℕ → Expr (Fin 6) := fun n => .var (match n with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 0)
  let v : Fin 5 → ZFSet.{u} := ![R.carrier,R.zero,R.one,R.add,R.mul]
  have H := SetFormula.comprehension h (fun _ : Fin 1 => B) (AlgebraFormula.extensionFormula 0) σ v (fun _ => hB)
  have he : {x | (AlgebraFormula.extensionFormula (0 : Fin 1)).interpret h (fun _ => B) (fun i => SetTerm.interpret h (σ i) (Fin.cons x v))} = nonsplitExtensions R B := by
    ext x
    exact (SetFormula.interpret_material_iff _ _ _ _).trans (AlgebraFormula.holds_extension B _)
  exact he ▸ H

/-- An internal class selects a nonsplit extension by a member of B at every right module outside A. -/
theorem nonsplitExtension_choice {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes)
    (R : RingCode.{u}) {A B : Set ZFSet.{u}} (hB : B ∈ classes) (hp : R.IsPair A B) :
    ∃ G ∈ classes, G ⊆ nonsplitExtensions R B ∧ ∀ X : ModuleCode.{u}, ModuleCode.RightAxioms R X →
      X.code ∉ A → ∃! t, Rel MaterialMem G X.code t := by
  classical
  obtain ⟨G,hG,sub,choose⟩ := h.class_uniformization (nonsplitExtensions_mem h R hB)
  refine ⟨G,hG,sub,fun X hX hx => choose _ ?_⟩
  have fail := mt (hp.left_iff X hX).2 hx
  simp only [RingCode.Orthogonal,not_forall] at fail
  obtain ⟨K,hK,hBK,E,hE,j,p,he,hn⟩ := fail
  exact ⟨_,(rel_material _ _ _).2 ⟨X,K,E,j,p,rfl,hX,hK,hE,hBK,he,hn⟩⟩

end Cotorsion.GBC
