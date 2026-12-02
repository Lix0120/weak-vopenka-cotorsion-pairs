import WvpCpc.Precover.Subadditive

namespace Cotorsion.InverseSets
universe u v
noncomputable section
variable {D : Type u} [Preorder D] (U : InverseSets.{u,v} D)

/-- A well-founded tree for player I in the game of compatible lifts. -/
inductive Attack : (i : D) → U.obj i → Type (max u v) where
  | move {i : D} {x : U.obj i} (j : D) (h : i ≤ j)
      (next : ∀ y : U.obj j, U.res h y = x → Attack j y) : Attack i x

def Winning (i : D) (x : U.obj i) : Prop := IsEmpty (U.Attack i x)

/-- Open determinacy for the game of Theorem 3.1. -/
theorem winning_iff (i : D) (x : U.obj i) : U.Winning i x ↔
    ∀ j (h : i ≤ j), ∃ y : U.obj j, U.res h y = x ∧ U.Winning j y := by
  classical
  constructor
  · intro w j h
    by_contra! hn
    exact w.false (.move j h (fun y e => (not_isEmpty_iff.mp (hn y e)).some))
  · intro w
    constructor
    rintro ⟨j,h,next⟩
    obtain ⟨y,e,hy⟩ := w j h
    exact hy.false (next y e)

/-- A family closed under all challenges gives a strategy for player II. -/
theorem winning_of_replies (R : ∀ i, Set (U.obj i))
    (extend : ∀ i x, x ∈ R i → ∀ j (h : i ≤ j), ∃ y ∈ R j, U.res h y = x)
    {i : D} {x : U.obj i} (hx : x ∈ R i) : U.Winning i x := by
  constructor
  intro t
  induction t with
  | move j h next ih =>
    obtain ⟨y,hy,e⟩ := extend _ _ hx j h
    exact ih y e hy

namespace Attack
variable {U}

def stage {i : D} {x : U.obj i} (t : U.Attack i x) : D := by cases t with | move j _ _ => exact j

theorem le_stage {i : D} {x : U.obj i} (t : U.Attack i x) : i ≤ t.stage := by
  cases t with | move _ h _ => exact h

def child {i : D} {x : U.obj i} (t : U.Attack i x) (y : U.obj t.stage) (e : U.res t.le_stage y = x) :
    U.Attack t.stage y := by cases t with | move _ _ f => exact f y e

abbrev Node := Σ i, Σ x, U.Attack i x

inductive IsChild : Node (U := U) → Node (U := U) → Prop where
  | mk {i : D} {x : U.obj i} (t : U.Attack i x) (y : U.obj t.stage) (e : U.res t.le_stage y = x) :
      IsChild ⟨t.stage,y,t.child y e⟩ ⟨i,x,t⟩

theorem acc {i : D} {x : U.obj i} (t : U.Attack i x) : Acc IsChild (⟨i,x,t⟩ : Node) := by
  induction t with
  | move j h next ih =>
    apply Acc.intro
    rintro _ ⟨_,y,e⟩
    exact ih y e

theorem wf : WellFounded (IsChild (U := U)) := ⟨fun ⟨_,_,t⟩ => acc t⟩

end Attack
end
end Cotorsion.InverseSets
