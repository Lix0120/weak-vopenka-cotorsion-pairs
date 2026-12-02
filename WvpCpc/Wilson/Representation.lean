import WvpCpc.Wilson.Seed
import Mathlib.Data.List.OfFn

namespace Cotorsion.Wilson
open Filter Set Function
universe u
noncomputable section

def listCode : List ZFSet.{u} → ZFSet.{u}
  | [] => ∅
  | x :: l => ZFSet.pair x (listCode l)

private theorem pair_not_empty (a b : ZFSet.{u}) : ZFSet.pair a b ≠ ∅ := by
  intro he
  have hm : ({a} : ZFSet) ∈ ZFSet.pair a b := ZFSet.mem_pair.mpr (Or.inl rfl)
  rw [he] at hm
  exact ZFSet.not_mem_empty _ hm

theorem listCode_injective : Injective listCode.{u} := by
  intro a
  induction a with
  | nil =>
    intro b he
    cases b with
    | nil => rfl
    | cons => exact (pair_not_empty _ _ he.symm).elim
  | cons x l ih =>
    intro b he
    cases b with
    | nil => exact (pair_not_empty _ _ he).elim
    | cons y t =>
      obtain ⟨rfl,ht⟩ := ZFSet.pair_inj.mp he
      rw [ih ht]

def wordCode {X : Type u} (i : X → ZFSet.{u}) (s : Word X) := listCode (List.ofFn (i ∘ s.2))

theorem wordCode_injective {X : Type u} {i : X → ZFSet.{u}} (hi : Injective i) : Injective (wordCode i) := by
  rintro ⟨n,a⟩ ⟨m,b⟩ e
  have he := listCode_injective e
  have len : n = m := by simpa using congrArg List.length he
  subst m
  exact congrArg (Sigma.mk n) (funext fun k => hi (congrFun (List.ofFn_injective he) k))

def wordSet {X : Type u} (i : X → ZFSet.{u}) (A : Set (Word X)) := ZFSet.range (fun s : A => wordCode i s.val)

theorem mem_wordSet {X : Type u} {i : X → ZFSet.{u}} (hi : Injective i) (A : Set (Word X)) (s : Word X) :
    wordCode i s ∈ wordSet i A ↔ s ∈ A := by
  rw [wordSet,ZFSet.mem_range]
  exact ⟨fun ⟨t,e⟩ => wordCode_injective hi e ▸ t.prop,fun hs => ⟨⟨s,hs⟩,rfl⟩⟩

namespace Hom
variable {P Q : PStructure.{u}} (h : Hom P Q)

abbrev value (f : Term.{u,u,u} P.X Q.X) := h.collapse (h.termClass f)

private theorem mem_value {z : ZFSet.{u}} {f : Term P.X Q.X} :
    z ∈ h.value f ↔ ∃ g : Term P.X Q.X, (∀ᶠ r in h.assignmentUltrafilter, g.val r ∈ f.val r) ∧ h.value g = z := by
  rw [value,h.mem_collapse]
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨g,rfl⟩ := Quotient.exists_rep y
    exact ⟨g,hy,e⟩
  · rintro ⟨g,hg,e⟩
    exact ⟨h.termClass g,hg,e⟩

private def binary (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (f g : Term P.X Q.X) : Term P.X Q.X :=
  Term.applyFinite (fun a : Fin 2 → _ => op (a 0) (a 1)) ![f,g]

private theorem value_empty : h.value (Term.const ∅) = ∅ := by
  apply ZFSet.ext
  intro z
  rw [h.mem_value]
  constructor
  · rintro ⟨g,hg,_⟩
    obtain ⟨r,hr⟩ := hg.exists
    exact (ZFSet.not_mem_empty _ hr).elim
  · simp

private theorem value_insert (f g : Term P.X Q.X) :
    h.value (binary Insert.insert f g) = insert (h.value f) (h.value g) := by
  apply ZFSet.ext
  intro z
  rw [h.mem_value,ZFSet.mem_insert_iff,h.mem_value]
  change (∃ k : Term P.X Q.X, (∀ᶠ r in h.assignmentUltrafilter, k.val r ∈ insert (f.val r) (g.val r)) ∧ _) ↔ _
  simp only [ZFSet.mem_insert_iff,Ultrafilter.eventually_or]
  constructor
  · rintro ⟨k,hk,e⟩
    rcases hk with h₁ | h₂
    · exact Or.inl (e.symm.trans (congrArg h.collapse ((h.class_eq k f).mpr h₁)))
    · exact Or.inr ⟨k,h₂,e⟩
  · rintro (rfl | ⟨k,hk,e⟩)
    · exact ⟨f,Or.inl Filter.EventuallyEq.rfl,rfl⟩
    · exact ⟨k,Or.inr hk,e⟩

private def pairTerm (f g : Term.{u,u,u} P.X Q.X) :=
  let single (a : Term P.X Q.X) := binary Insert.insert a (Term.const ∅)
  let double (a b : Term P.X Q.X) := binary Insert.insert a (single b)
  double (single f) (double f g)

private theorem value_pair (f g : Term.{u,u,u} P.X Q.X) :
    h.value (pairTerm f g) = ZFSet.pair (h.value f) (h.value g) := by
  simp only [pairTerm,h.value_insert,h.value_empty]
  rfl

private def listTerm : List (Term.{u,u,u} P.X Q.X) → Term P.X Q.X
  | [] => Term.const ∅
  | f :: l => pairTerm f (listTerm l)

private theorem listTerm_apply (l : List (Term.{u,u,u} P.X Q.X)) (r : Q.X → P.X) :
    (listTerm l).val r = listCode (l.map fun f => f.val r) := by
  induction l with
  | nil => rfl
  | cons f l ih => exact congrArg (ZFSet.pair (f.val r)) ih

private theorem value_listTerm (l : List (Term.{u,u,u} P.X Q.X)) :
    h.value (listTerm l) = listCode (l.map h.value) := by
  induction l with
  | nil => exact h.value_empty
  | cons f l ih => exact (h.value_pair _ _).trans (congrArg _ ih)

/-- Wilson, Claim 3.10. Every P-structure morphism on transitive material sets
is derived from the collapsed elementary embedding. -/
theorem derived (i : P.X → ZFSet.{u}) (j : Q.X → ZFSet.{u}) (inj : Injective i)
    (hi : ∀ x z, z ∈ i x ↔ ∃ t, P.E t x ∧ i t = z)
    (hj : ∀ x z, z ∈ j x ↔ ∃ t, Q.E t x ∧ j t = z)
    (A : Set (Word P.X)) (s : Word Q.X) :
    s ∈ h.map A ↔ wordCode j s ∈ (h.embedding (wordSet i A)).val := by
  obtain ⟨n,b⟩ := s
  let f (k : Fin n) := Term.ofTuple (fun _ : Fin 1 => b k) (fun a => i (a 0))
  let l := List.ofFn f
  have hl : h.value (listTerm l) = wordCode j ⟨n,b⟩ := by
    rw [h.value_listTerm,List.map_ofFn]
    apply congrArg (fun t : Fin n → ZFSet => listCode (List.ofFn t))
    exact funext fun k => h.collapse_seed i j hi hj (b k)
  rw [h.eval_map,← hl,h.embedding_val,h.collapse_mem_collapse,h.class_mem]
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro r
  rw [listTerm_apply]
  change _ ↔ listCode ((List.ofFn f).map (fun t => t.val r)) ∈ wordSet i A
  rw [List.map_ofFn]
  exact (mem_wordSet inj A ⟨n,r ∘ b⟩).symm

theorem contains_seed (i : P.X → ZFSet.{u}) (j : Q.X → ZFSet.{u})
    (hi : ∀ x z, z ∈ i x ↔ ∃ t, P.E t x ∧ i t = z)
    (hj : ∀ x z, z ∈ j x ↔ ∃ t, Q.E t x ∧ j t = z) (y : Q.X) :
    j y ∈ (h.embedding (ZFSet.range i)).val := by
  rw [← h.collapse_seed i j hi hj y,h.embedding_val,h.collapse_mem_collapse]
  change ∀ᶠ r : Q.X → P.X in h.assignmentUltrafilter, i (r y) ∈ ZFSet.range i
  exact Filter.Eventually.of_forall fun r => ZFSet.mem_range.mpr ⟨r y,rfl⟩

end Hom
end
end Cotorsion.Wilson
