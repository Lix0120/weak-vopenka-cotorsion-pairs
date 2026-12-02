import WvpCpc.Colorings.ForcesISP

namespace Cotorsion.Colorings.BooleanNames
open Set Cardinal
universe u v
variable {D : Type u} {B : Type v} [CompleteBooleanAlgebra B]

abbrev Tag (B : Type v) (D : Type u) := D ⊕ (D → B)

/-- Equality below p for the point and powerset sorts. -/
def EqualTag (p : B) : Tag B D → Tag B D → Prop
  | .inl x,.inl y => p = ⊥ ∨ x = y
  | .inr s,.inr t => EqAt p s t
  | _,_ => p = ⊥

def InCarrier (U : D → B) (p : B) : Tag B D → Prop
  | .inl x => p ≤ U x
  | .inr s => SubsetAt p s U

/-- A partial enumeration of a set of names. Values of a name for a subset
may be equal on a condition without being equal on the top condition. -/
def SmallAt (p : B) (μ : Ordinal.{u}) (A : Tag B D → B) : Prop :=
  ∃ α : Ordinal.{u}, α < μ ∧ ∃ f : α.toType → Element B (Tag B D),
    ∀ q ≤ p, q ≠ ⊥ → ∀ z, q ≤ A z → ∃ r ≤ q, r ≠ ⊥ ∧ ∃ i w, r ≤ (f i).val w ∧ EqualTag r z w

/-- Club functions on the two sorts, with values of cardinality less than μ. -/
structure ClubName (μ : Ordinal.{u}) (b : B) (U : D → B) where
  val : List (Tag B D) → Tag B D → B
  congr : ∀ {q l l' z z'}, q ≤ b → List.Forall₂ (EqualTag q) l l' → EqualTag q z z' →
    q ⊓ val l z = q ⊓ val l' z'
  carrier : ∀ q ≤ b, ∀ l, (∀ v ∈ l, InCarrier U q v) → ∀ z, q ≤ val l z → InCarrier U q z
  small : ∀ q ≤ b, q ≠ ⊥ → ∀ l, (∀ v ∈ l, InCarrier U q v) → ∃ r ≤ q, r ≠ ⊥ ∧ SmallAt r μ (val l)

def Relation.onCarrier (Q : Relation B D) (U : D → B) : Relation B D where
  holds q a e x y h := q ≤ U x ∧ q ≤ U y ∧ SubsetAt q h U ∧ Q.holds q a e x y h
  mono hp h := ⟨hp.trans h.1,hp.trans h.2.1,subset_mono hp h.2.2.1,Q.mono hp h.2.2.2⟩
  congr eq heq h := ⟨h.1,h.2.1,subset_trans heq.2 h.2.2.1,Q.congr eq heq h.2.2.2⟩

/-- The Boolean-valued stationary guessing-model formulation on a set and its
powerset. U ranges over arbitrary names for subsets of a ground index set.
The club function and the countable language may have names as parameters. -/
def ISPAt (b : B) (μ : Ordinal.{u}) : Prop :=
  ∀ (D : Type u) (U : D → B), ∀ (I : Type) [Countable I] (Q : I → Relation B D) (C : ClubName μ b U),
    ∀ d : D, ∀ t ≤ b, t ≤ U d → t ≠ ⊥ →
    ∃ p ≤ t, p ≠ ⊥ ∧ ∃ N : GuessingAt (fun i => (Q i).onCarrier U) p d,
      (∀ q ≤ p, ∀ z, q ≤ Sum.elim N.E N.M z → InCarrier U q z) ∧
      SmallAt p μ (Sum.elim N.E N.M) ∧
      ∀ q ≤ p, ∀ l, (∀ v ∈ l, q ≤ Sum.elim N.E N.M v) → ∀ z, q ≤ C.val l z → q ≤ Sum.elim N.E N.M z

def ForcesISP (B : Type v) [CompleteBooleanAlgebra B] (μ : Ordinal.{u}) := ISPAt (⊤ : B) μ

private def emptyClub {μ : Ordinal.{u}} (hμ : 0 < μ) (b : B) (U : D → B) : ClubName μ b U where
  val _ _ := ⊥
  congr _ _ _ := rfl
  carrier q _ _ _ z hz := by
    have h : q = ⊥ := bot_unique hz
    subst q
    cases z with
    | inl x => exact bot_le
    | inr S => exact fun x => inf_le_left.trans bot_le
  small q _ hn _ _ := ⟨q,le_rfl,hn,0,hμ,fun _ => ⟨fun _ => ⊥,fun _ _ _ => disjoint_bot_left⟩,
    fun r _ hr _ h => (hr (bot_unique h)).elim⟩

theorem ISPAt.reflects {μ : Ordinal.{u}} {b : B} (h : ISPAt b μ) (hμ : 0 < μ) : ReflectsGuessing b μ := by
  intro D d I hI Q t ht ht'
  let U : D → B := fun _ => ⊤
  obtain ⟨p,hp,pn,N,_,⟨α,hα,f,hf⟩,_⟩ := h D U I Q (emptyClub hμ _ _) d t ht le_top ht'
  let N' : GuessingAt Q p d := {
    E := N.E
    M := N.M
    param := N.param
    extensional := N.extensional
    countable_subset := N.countable_subset
    internal := N.internal
    guess := N.guess
    elementary := by
      intro i q a e x y v hq qn ha he hval
      obtain ⟨r,hr,rn,x',y',v',hx,hy,hv,hval'⟩ := N.elementary i (x := x) (y := y) (h := v) hq qn ha he ⟨le_top,le_top,fun _ => le_top,hval⟩
      exact ⟨r,hr,rn,x',y',v',hx,hy,hv,hval'.2.2.2⟩ }
  let g (i : α.toType) : Element B D := ⟨fun x => (f i).val (.inl x),fun _ _ h => (f i).disjoint (fun e => h (Sum.inl.inj e))⟩
  refine ⟨p,hp,pn,N',α,hα,g,fun x => (le_iff_dense _ _).mpr ?_⟩
  intro q hq hn
  obtain ⟨r,hr,rn,i,w,hw,he⟩ := hf q (hq.trans inf_le_left) hn (.inl x) (hq.trans inf_le_right)
  cases w with
  | inr _ => exact (rn he).elim
  | inl y =>
    obtain rfl := he.resolve_left rn
    exact ⟨r,hr,rn,hw.trans (le_iSup (fun i => (g i).val x) i)⟩

end Cotorsion.Colorings.BooleanNames
