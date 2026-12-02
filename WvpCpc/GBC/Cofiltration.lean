import WvpCpc.GBC.KernelPoints
import WvpCpc.GBC.ExtensionFormula

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

def OrdLE (r : M → M → Prop) (i j : M) := r i j ∨ i = j

theorem OrdLE.ordinal {i j : M} (ij : OrdLE r i j) (oj : OrdinalIn r j) : OrdinalIn r i := ij.elim (Model.ordinal_mem oj) (fun e => e ▸ oj)
theorem OrdLE.trans {i j k : M} (ij : OrdLE r i j) (jk : OrdLE r j k) (ok : OrdinalIn r k) : OrdLE r i k := by
  rcases ij with ij | rfl
  · exact jk.elim (fun e => Or.inl (ok.1 _ e _ ij)) (fun e => Or.inl (e ▸ ij))
  · exact jk

namespace InternalModule
variable {R : RingFields M} {η : M}

/-- The internal module data of a continuous cofiltration indexed by the ordinals at most η. -/
structure Cofiltration (h : Model r classes) (R : RingFields M) (η : M) where
  ordinal : OrdinalIn r η
  K : M → Fields M
  internal : ∀ l, h.ClassMap (fun i => K i l)
  transition : M → M
  transition_class : h.ClassMap transition
  module : ∀ i, OrdLE r i η → RightModule h R (K i)
  linear : ∀ i j, OrdLE r j η → OrdLE r i j → Linear h (R 0) (K j) (K i) (transition (h.opair i j))
  onto : ∀ i j, OrdLE r j η → OrdLE r i j → ∀ x, r x (K i 0) → ∃ y, r y (K j 0) ∧ h.value (transition (h.opair i j)) y = x
  id : ∀ i, OrdLE r i η → transition (h.opair i i) = h.identity (K i 0)
  comp : ∀ i j k, OrdLE r k η → OrdLE r j k → OrdLE r i j → ∀ x, r x (K k 0) →
    h.value (transition (h.opair i j)) (h.value (transition (h.opair j k)) x) = h.value (transition (h.opair i k)) x
  zero : ∀ x, r x (K h.emptySet 0) → x = K h.emptySet 1
  limit : ∀ a, OrdLE r a η → a ≠ h.emptySet → h.successor (h.unionSet a) ≠ a → ∀ s,
    (∀ p, r p s → InDomain r a p) → (∀ i, r i a → ∃! y, GraphEntry r s i y) →
    (∀ i, r i a → r (h.value s i) (K i 0)) →
    (∀ i, r i a → ∀ j, r j i → h.value (transition (h.opair j i)) (h.value s i) = h.value s j) →
    ∃! y, r y (K a 0) ∧ ∀ i, r i a → h.value (transition (h.opair i a)) y = h.value s i

namespace Cofiltration
variable (T : Cofiltration h R η)
noncomputable def map (i j : M) := T.transition (h.opair i j)

include T in
theorem zero_le : OrdLE r h.emptySet η := by
  by_cases e : η = h.emptySet
  · exact Or.inr e.symm
  · exact Or.inl (h.empty_mem_ordinal T.ordinal e)

include T in
theorem successor_le {i : M} (e : r i η) : OrdLE r (h.successor i) η := by
  apply (h.ordinal_subset (h.successor_ordinal (Model.ordinal_mem T.ordinal e)) T.ordinal).1
  intro j hj
  exact ((h.mem_successor _ _).1 hj).elim (fun eq => eq ▸ e) (T.ordinal.1 _ e _)

def Step (C : Fin 2 → Set M) (V : Fields M) := ∀ i, r i η → ∃ B : Fields M, ∃ j,
  RightModule h R B ∧ Orthogonal h C R V B ∧ ExactSequence h (R 0) B (T.K (h.successor i)) (T.K i) j (T.map i (h.successor i))
end Cofiltration

namespace Diagram.IsRecursion
variable {C : Fin 2 → Set M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
noncomputable section
open scoped Classical

private def fullKernelMap (h : Model r classes) (R : RingFields M) (G : Set M) (X₀ : Fields M) (z : M) :=
  if h.first z = h.second z then h.identity (stageKernel h R G X₀ (h.first z) 0) else kernelMap h R G X₀ (h.first z) (h.second z)

private theorem fullMap_self (a : M) : fullKernelMap h R G X₀ (h.opair a a) = h.identity (stageKernel h R G X₀ a 0) := by simp [fullKernelMap]

private theorem fullMap_lt {a b : M} (ab : r a b) : fullKernelMap h R G X₀ (h.opair a b) = kernelMap h R G X₀ a b := by
  have e : a ≠ b := fun eq => h.mem_irrefl b (eq ▸ ab)
  simp [fullKernelMap,e]

def kernelCofiltration (ring : RingAxioms h R) (hX : RightModule h R X₀) (oη : OrdinalIn r η) : Cofiltration h R η where
  ordinal := oη
  K := stageKernel h R G X₀
  internal := T.kernelField_class
  transition := fullKernelMap h R G X₀
  transition_class := Model.ClassMap.ite h (h.classMap_first.equalizer h h.classMap_second)
    ((h.classMap_first.comp h (T.kernelField_class 0)).comp h h.classMap_identity) T.kernelBonding_class
  module := fun i le => kernel_module h ring (T.module hX (le.ordinal oη)) hX (T.root_linear hX (le.ordinal oη))
  linear := by
    intro i j jb ij
    rcases ij with e | rfl
    · rw [fullMap_lt e]
      exact T.kernel_linear hX (jb.ordinal oη) e
    · rw [fullMap_self]
      exact Linear.identity h _ (kernel_module h ring (T.module hX (jb.ordinal oη)) hX (T.root_linear hX (jb.ordinal oη)))
  onto := by
    intro i j jb ij x hx
    rcases ij with e | rfl
    · rw [fullMap_lt e]
      exact T.kernel_surjective ring hX (jb.ordinal oη) e hx
    · rw [fullMap_self]
      exact ⟨x,hx,h.identity_value hx⟩
  id := fun i _ => fullMap_self _
  comp := by
    intro i j k kb jk ij x hx
    rcases ij with ij | eq
    · rcases jk with jk | eq
      · rw [fullMap_lt ij,fullMap_lt jk,fullMap_lt ((kb.ordinal oη).1 _ jk _ ij)]
        exact T.kernel_commutes hX (kb.ordinal oη) jk ij hx
      · subst j
        rw [fullMap_self,h.identity_value hx]
    · subst i
      rw [fullMap_self]
      apply h.identity_value
      rcases jk with jk | eq
      · rw [fullMap_lt jk]
        exact h.value_mem (T.kernel_linear hX (kb.ordinal oη) jk).func hx
      · subst j
        rwa [fullMap_self,h.identity_value hx]
  zero := fun x hx => by
    change x = towerObject h G h.emptySet 1
    rw [T.base]
    exact (T.kernel_zero hX x).1 hx
  limit := by
    intro a oa nz lim s dom func mem co
    have H := T.kernel_points ring hX (oa.ordinal oη) nz lim s dom func mem (fun i hi j ji => by simpa only [fullMap_lt ji] using co i hi j ji)
    obtain ⟨y,⟨hy,ey⟩,uq⟩ := H
    exact ⟨y,⟨hy,fun i hi => by rw [fullMap_lt hi]; exact ey i hi⟩,fun z hz => uq z ⟨hz.1,fun i hi => by simpa only [fullMap_lt hi] using hz.2 i hi⟩⟩

theorem cofiltration_step (ring : RingAxioms h R) (hX : RightModule h R X₀) (oη : OrdinalIn r η)
    (left : ∀ i, r i η → InternalModule.code h (towerObject h G i) ∉ C 0) (V : Fields M)
    (orth : ∀ B : Fields M, IsModule h C R B → InternalModule.code h B ∈ C 1 → Orthogonal h C R V B) :
    (T.kernelCofiltration ring hX oη).Step C V := by
  intro i hi
  have oi := Model.ordinal_mem oη hi
  obtain ⟨B,j,hB,bB,sh⟩ := T.kernel_successor_sequence ring hX oi (left i hi)
  have e : r i (h.successor i) := (h.mem_successor _ _).2 (Or.inl rfl)
  exact ⟨B,j,(isModule_iff_rightModule h C R B).1 hB,orth B hB bB,by
    simpa [Cofiltration.map,kernelCofiltration,fullMap_lt e] using (shortExact_iff h C).1 sh⟩

end
end Diagram.IsRecursion
end InternalModule
end Cotorsion.GBC
