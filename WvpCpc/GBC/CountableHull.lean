import WvpCpc.GBC.ClassFormula
import Mathlib.ModelTheory.Substructures

namespace Cotorsion.GBC
open Set FirstOrder
universe u v
variable {M : Type u} {C : Type v}

structure ClassHull (M : Type u) (C : Type v) where
  sets : Set M
  classes : Set C

namespace ClassHull

def mem (T : ClassHull M C) (r : M → M → Prop) (x y : T.sets) := r x y
def pred (T : ClassHull M C) (c : C → Set M) (A : T.classes) : Set T.sets := {x | x.1 ∈ c A}

def IsElementary (T : ClassHull M C) (r : M → M → Prop) (c : C → Set M) :=
  ∀ {k n} (φ : ClassFormula k n) (K : Fin k → T.classes) (x : Fin n → T.sets),
    φ.realize (T.mem r) (T.pred c) K x ↔ φ.realize r c (Subtype.val ∘ K) (Subtype.val ∘ x)

private abbrev Symbols (m : ℕ) := Σ k n : ℕ, (Fin k → Fin m) × (Fin n → Fin m) ×
  (ClassFormula k (n+1) ⊕ ClassFormula (k+1) n)

private def language : Language := ⟨Symbols, fun _ => Empty⟩

noncomputable section
variable [Nonempty M] [Nonempty C] (r : M → M → Prop) (c : C → Set M)

private def witness {X : Type*} [Nonempty X] (p : X → Prop) : X :=
  open Classical in if h : ∃ x, ¬ p x then h.choose else Classical.arbitrary X

private theorem witness_spec {X : Type*} [Nonempty X] {p : X → Prop} (h : ∃ x, ¬ p x) :
    ¬ p (witness p) := by
  classical
  simpa [witness, dif_pos h] using h.choose_spec

private def interpret (m : ℕ) (f : Symbols m) (v : Fin m → M ⊕ C) : M ⊕ C :=
  let K := fun i => (v (f.2.2.1 i)).elim (fun _ => Classical.arbitrary C) id
  let x := fun j => (v (f.2.2.2.1 j)).elim id (fun _ => Classical.arbitrary M)
  match f.2.2.2.2 with
  | .inl φ => .inl (witness fun a => φ.realize r c K (Fin.cons a x))
  | .inr φ => .inr (witness fun A => φ.realize r c (Fin.cons A K) x)

/-- A countable elementary substructure containing the given set and class parameters. -/
theorem exists_countable (A : Set M) (B : Set C) (hA : A.Countable) (hB : B.Countable) :
    ∃ T : ClassHull M C, A ⊆ T.sets ∧ B ⊆ T.classes ∧ T.sets.Countable ∧
      T.classes.Countable ∧ T.IsElementary r c := by
  classical
  letI : language.Structure (M ⊕ C) :=
    ⟨fun {m} f => interpret r c m f, fun {m} f => nomatch f⟩
  let S : Set (M ⊕ C) := Sum.inl '' A ∪ Sum.inr '' B
  let H := Language.Substructure.closure language S
  have cS : S.Countable := (hA.image _).union (hB.image _)
  haveI : Countable (Σ m, language.Functions m) := by
    change Countable (Σ m, Symbols m)
    infer_instance
  have cH : (H : Set (M ⊕ C)).Countable := cS.substructure_closure language
  let T : ClassHull M C := ⟨Sum.inl ⁻¹' (H : Set (M ⊕ C)), Sum.inr ⁻¹' (H : Set (M ⊕ C))⟩
  have sub : S ⊆ H := Language.Substructure.subset_closure
  refine ⟨T, fun a ha => sub (Or.inl ⟨a,ha,rfl⟩), fun b hb => sub (Or.inr ⟨b,hb,rfl⟩),
    cH.preimage Sum.inl_injective, cH.preimage Sum.inr_injective, ?_⟩
  intro k n φ K x
  let args {i j} (F : Fin i → T.classes) (y : Fin j → T.sets) : Fin (i+j) → M ⊕ C :=
    Fin.append (fun a => Sum.inr (F a).1) (fun b => Sum.inl (y b).1)
  have inside {i j} (F : Fin i → T.classes) (y : Fin j → T.sets) (t : Fin (i+j)) :
      args F y t ∈ H :=
    Fin.addCases (fun a => by simpa only [args, Fin.append_left] using
      (show Sum.inr (F a).1 ∈ H from (F a).2))
      (fun b => by simpa only [args, Fin.append_right] using
        (show Sum.inl (y b).1 ∈ H from (y b).2)) t
  induction φ with
  | falsum => rfl
  | eq _ _ => exact Subtype.ext_iff
  | mem _ _ => rfl
  | pred _ _ => rfl
  | imp _ _ hp hq => exact imp_congr (hp K x) (hq K x)
  | @allSet k n φ ih =>
    change (∀ a, _) ↔ ∀ a, _
    have point (a : T.sets) := ih K (Fin.cons a x)
    have e (a : T.sets) : Subtype.val ∘ Fin.cons a x = Fin.cons a.1 (Subtype.val ∘ x) := by
      funext j; exact Fin.cases rfl (fun _ => rfl) j
    simp only [e] at point
    constructor
    · intro h a
      by_contra bad
      let p := fun y => φ.realize r c (Subtype.val ∘ K) (Fin.cons y (Subtype.val ∘ x))
      have ex : ∃ y, ¬ p y := ⟨a,bad⟩
      let f : Symbols (k+n) := ⟨k,n,Fin.castAdd n,Fin.natAdd k,Sum.inl φ⟩
      have hm := H.fun_mem f (args K x) (inside K x)
      change interpret r c _ f _ ∈ H at hm
      have hw : witness p ∈ T.sets := by
        simpa [interpret,f,args,T,p,Function.comp_def] using hm
      exact witness_spec ex ((point ⟨_,hw⟩).1 (h _))
    · exact fun h a => (point a).2 (h a.1)
  | @allClass k n φ ih =>
    change (∀ F, _) ↔ ∀ F, _
    have point (F : T.classes) := ih (Fin.cons F K) x
    have e (F : T.classes) : Subtype.val ∘ Fin.cons F K = Fin.cons F.1 (Subtype.val ∘ K) := by
      funext j; exact Fin.cases rfl (fun _ => rfl) j
    simp only [e] at point
    constructor
    · intro h F
      by_contra bad
      let p := fun A => φ.realize r c (Fin.cons A (Subtype.val ∘ K)) (Subtype.val ∘ x)
      have ex : ∃ A, ¬ p A := ⟨F,bad⟩
      let f : Symbols (k+n) := ⟨k,n,Fin.castAdd n,Fin.natAdd k,Sum.inr φ⟩
      have hm := H.fun_mem f (args K x) (inside K x)
      change interpret r c _ f _ ∈ H at hm
      have hw : witness p ∈ T.classes := by
        simpa [interpret,f,args,T,p,Function.comp_def] using hm
      exact witness_spec ex ((point ⟨_,hw⟩).1 (h _))
    · exact fun h F => (point F).2 (h F.1)

end
end ClassHull
end Cotorsion.GBC
