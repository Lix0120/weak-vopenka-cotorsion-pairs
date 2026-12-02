import WvpCpc.GBC.OrdinalTower

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

namespace Model

theorem value_of_single_entry {f x y : M} (hy : GraphEntry r f x y) (uniq : ∀ z, GraphEntry r f x z → z = y) : h.value f x = y := by
  apply Eq.symm
  apply h.valueOf_iff.1
  exact fun t => ⟨fun ht => ⟨y,hy,ht⟩,fun ⟨z,hz,ht⟩ => uniq z hz ▸ ht⟩

include h in
theorem initial_entry {a s : M} {G : Set M} (hs : ∀ z, r z s ↔ z ∈ G ∧ InDomain r a z) (i y : M) :
    GraphEntry r s i y ↔ Rel r G i y ∧ r i a := by
  rw [h.graphEntry_iff,hs,h.inDomain_opair,h.rel_iff]

theorem initial_domain {a s : M} {G : Set M} (hs : ∀ z, r z s ↔ z ∈ G ∧ InDomain r a z)
    (H : ∀ i, r i a → ∃ y, Rel r G i y) : h.domain s = a := by
  apply h.extensional
  intro i
  rw [h.mem_domain]
  simp_rw [h.initial_entry hs]
  exact ⟨fun ⟨_,_,hi⟩ => hi,fun hi => by obtain ⟨y,hy⟩ := H i hi; exact ⟨y,hy,hi⟩⟩

theorem initial_value {a s i y : M} {G : Set M} (hs : ∀ z, r z s ↔ z ∈ G ∧ InDomain r a z) (hi : r i a)
    (hy : Rel r G i y) (H : ∃! z, Rel r G i z) : h.value s i = y :=
  h.value_of_single_entry ((h.initial_entry hs i y).2 ⟨hy,hi⟩) fun _ hz => H.unique ((h.initial_entry hs _ _).1 hz).1 hy

end Model

namespace InternalModule.Diagram

def GoodStage (R : RingFields M) (G : Set M) (a : M) := ∃ (X : Fields M) (F : M), Rel r G a (node h X F) ∧
  RightModule h R X ∧ ∀ i, r i a → ∀ (Y : Fields M) T, Rel r G i (node h Y T) →
    Linear h (R 0) X Y (h.value F i) ∧
      ∀ j, r j i → ∀ x, r x (X 0) → h.value (h.value T j) (h.value (h.value F i) x) = h.value (h.value F j) x

open AlgebraFormula
private def goodStageFormula : SetFormula 1 :=
  let n (i F : ℕ) := Expr.pair (moduleCode i) (var F)
  let leg (F i : ℕ) := Expr.app (var F) (var i)
  ex4 6 (.ex 10 (conjunction [.pred 0 (.pair (var 5) (n 6 10)),moduleAt 6,
    .allIn 11 (var 5) (all4 12 (.all 16 (.imp (.pred 0 (.pair (var 11) (n 12 16))) (.conj
      (linear.call ([var 0] ++ fields 6 ++ fields 12 ++ [leg 10 11]))
      (.allIn 17 (var 11) (.allIn 18 (var 6) (.eq (.app (leg 16 17) (.app (leg 10 11) (var 18))) (.app (leg 10 17) (var 18))))))))) ]))

private theorem eta4 (X : Fields M) : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl

private theorem goodStage_iff (ρ : ℕ → M) (G : Set M) :
    goodStageFormula.interpret h (fun _ => G) ρ ↔ GoodStage h ![ρ 0,ρ 1,ρ 2,ρ 3,ρ 4] G (ρ 5) := by
  simp [goodStageFormula,ex4,all4,moduleAt,fields,ringFields,moduleCode,conjunction,var,SetFormula.allIn,SetFormula.interpret,
    SetFormula.interpret_call,SetTerm.interpret,Function.update,GoodStage,node,InternalModule.code,h.rel_iff,-exists_and_left,-exists_and_right]
  constructor
  · rintro ⟨x,z,a,s,F,hF,hX,H⟩
    exact ⟨![x,z,a,s],F,hF,hX,fun i hi Y T e => by simpa only [eta4] using H i hi (Y 0) (Y 1) (Y 2) (Y 3) T e⟩
  · rintro ⟨X,F,hF,hX,H⟩
    exact ⟨X 0,X 1,X 2,X 3,F,hF,eta4 X ▸ hX,fun i hi x z a s T e => by simpa only [eta4] using H i hi ![x,z,a,s] T e⟩

theorem badStages_mem (R : RingFields M) {G : Set M} (hG : G ∈ classes) :
    {a | OrdinalIn r a ∧ ¬GoodStage h R G a} ∈ classes := by
  let σ : ℕ → Expr (Fin 6) := fun i => .var (match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 0)
  let φ : Elementary 1 6 := (Elementary.ordinal 0).conj (goodStageFormula.compile σ).neg
  have he : φ.classOf r (fun _ => G) R = {a | OrdinalIn r a ∧ ¬GoodStage h R G a} := by
    ext a
    simp only [φ,Elementary.classOf,Set.mem_setOf_eq,Elementary.realize_conj,Elementary.realize_ordinal,Elementary.realize_neg,
      Fin.cons_zero,SetFormula.realize_compile h,goodStage_iff]
    have eqv : ![R 0,R 1,R 2,R 3,R 4] = R := by funext i; fin_cases i <;> rfl
    change (OrdinalIn r a ∧ ¬GoodStage h ![R 0,R 1,R 2,R 3,R 4] G a) ↔ _
    rw [eqv]
  exact he ▸ h.comprehension φ (fun _ => G) (fun _ => hG) R

end InternalModule.Diagram
end Cotorsion.GBC
