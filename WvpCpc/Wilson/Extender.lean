import WvpCpc.Wilson.PStructure

namespace Cotorsion.Wilson
open Filter Set
universe u v

def slice {X : Type u} {n : ℕ} (a : Set (Fin n → X)) : Set (Word X) :=
  (Sigma.mk (β := fun m => Fin m → X) n) '' a

@[simp] theorem mem_slice {X : Type u} {n : ℕ} (a : Set (Fin n → X)) (x : Fin n → X) :
    (⟨n,x⟩ : Word X) ∈ slice a ↔ x ∈ a :=
  ⟨fun ⟨_,h,e⟩ => sigma_mk_injective e ▸ h,fun h => ⟨x,h,rfl⟩⟩

theorem slice_mono {X : Type u} {n : ℕ} : Monotone (@slice X n) := fun _ _ hs => Set.image_mono hs

theorem slice_subset {X : Type u} {n : ℕ} (a : Set (Fin n → X)) : slice a ⊆ level X n :=
  fun _ ⟨_,_,e⟩ => e ▸ rfl

theorem slice_univ (X : Type u) (n : ℕ) : slice (Set.univ : Set (Fin n → X)) = level X n := by
  ext ⟨m,x⟩
  constructor
  · exact fun h => slice_subset _ h
  · rintro (rfl : m = n)
    exact ⟨x,trivial,rfl⟩

theorem slice_compl {X : Type u} {n : ℕ} (a : Set (Fin n → X)) :
    slice aᶜ = level X n ∩ (slice a)ᶜ := by
  ext ⟨m,x⟩
  by_cases h : m = n
  · subst m; simp [level]
  · constructor
    · intro h'; exact (h (slice_subset _ h')).elim
    · intro h'; exact (h h'.1).elim

theorem slice_inter {X : Type u} {n : ℕ} (a b : Set (Fin n → X)) :
    slice (a ∩ b) = slice a ∩ slice b := Set.image_inter sigma_mk_injective

theorem pull_slice {X : Type u} {n m : ℕ} (π : Fin m → Fin n) (a : Set (Fin m → X)) :
    pull π (slice a) = slice ((fun x => x ∘ π) ⁻¹' a) := by
  ext s
  constructor
  · rintro ⟨x,rfl,h⟩
    exact ⟨x,(mem_slice a (x ∘ π)).mp h,rfl⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨x,rfl,(mem_slice _ _).mpr h⟩

namespace Hom
variable {P : PStructure.{u}} {Q : PStructure.{v}} (h : Hom P Q)

private def fiber {n : ℕ} (b : Fin n → Q.X) : Filter (Fin n → P.X) where
  sets := {s | (⟨n,b⟩ : Word Q.X) ∈ h.map (slice s)}
  univ_sets := by change _ ∈ h.map (slice Set.univ); rw [slice_univ,h.level]; rfl
  sets_of_superset := fun ha hs => h.monotone (slice_mono hs) ha
  inter_sets {s t} ha hb := by change _ ∈ h.map (slice (s ∩ t)); rw [slice_inter,h.inter]; exact ⟨ha,hb⟩

/-- The ultrafilter indexed by the tuple b in Wilson's extender. -/
def ultrafilter {n : ℕ} (b : Fin n → Q.X) : Ultrafilter (Fin n → P.X) :=
  Ultrafilter.ofComplNotMemIff (h.fiber b) (fun s => by
    change (¬ (⟨n,b⟩ : Word Q.X) ∈ h.map (slice sᶜ)) ↔ _
    rw [slice_compl,h.inter,h.level,h.compl]
    change (¬ (n = n ∧ ¬ (⟨n,b⟩ : Word Q.X) ∈ h.map (slice s))) ↔ (⟨n,b⟩ : Word Q.X) ∈ h.map (slice s)
    simp)

@[simp] theorem mem_ultrafilter {n : ℕ} (b : Fin n → Q.X) (s : Set (Fin n → P.X)) :
    s ∈ h.ultrafilter b ↔ (⟨n,b⟩ : Word Q.X) ∈ h.map (slice s) := Iff.rfl

/-- Coherence of the ultrafilters under every map of coordinate indices. -/
theorem coherence {n m : ℕ} (b : Fin n → Q.X) (π : Fin m → Fin n) (s : Set (Fin m → P.X)) :
    ((fun x => x ∘ π) ⁻¹' s) ∈ h.ultrafilter b ↔ s ∈ h.ultrafilter (b ∘ π) := by
  simp only [mem_ultrafilter,← pull_slice,h.pull _ _ (slice_subset _)]
  constructor
  · rintro ⟨x,he,hm⟩
    exact sigma_mk_injective he ▸ hm
  · exact fun hm => ⟨b,rfl,hm⟩

end Hom
end Cotorsion.Wilson
