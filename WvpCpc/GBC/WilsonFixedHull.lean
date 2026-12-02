import WvpCpc.GBC.WilsonJonssonReflection
import WvpCpc.GBC.WilsonFixedNaturals

namespace Cotorsion.GBC.Wilson.LocalEmbedding
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {U W j : M} (J : LocalEmbedding h U W j)
include J

/-- Fixing the base set fixes the union of its iterated power sets. -/
theorem fixed_hull {N : NaturalNumbers h} {D f : M} (s : PowerSequence N D f)
    (nu : r N.set U) (fu : r f U) (bu : r (h.range f) U) (bw : r (h.range f) W) (xu : r (PowerSequence.hull h f) U)
    (dfix : h.value j D = D) : h.value j (PowerSequence.hull h f) = PowerSequence.hull h f := by
  obtain ⟨_,fs⟩ := s.func
  have sf : IsFunction r N.set (h.range f) f := h.IsFunction_of_values fs (fun i hi => h.mem_range.2 ⟨i,h.entry_value fs hi⟩)
  have ins (i : M) (hi : r i N.set) : r (h.value f i) U := J.source _ bu _ (h.value_mem sf hi)
  have fix : ∀ i, r i N.set → h.value j (h.value f i) = h.value f i := by
    let g := (h.classMap_const f).apply h h.classMap_id
    have cls := ((h.classMap_const j).apply h g).equalizer h g
    apply N.induction_class cls (show h.value j (h.value f h.emptySet) = h.value f h.emptySet from s.zero ▸ dfix)
    intro i hi ih
    change h.value j (h.value f i) = h.value f i at ih
    change h.value j (h.value f (h.successor i)) = h.value f (h.successor i)
    have su := ins _ (N.succ hi)
    rw [s.succ i hi] at su ⊢
    refine (J.map_power (ins _ hi) su ?_).trans (congrArg h.powerSet ih)
    rw [ih,← s.succ i hi]
    exact J.target _ (J.target _ bw _ (h.value_mem sf (N.succ hi)))
  let X := PowerSequence.hull h f
  let φ : BoundedFormula := .conj
    (.allIn 5 0 (.exIn 6 1 (.exIn 7 2 (.conj (.entry 3 6 7) (.mem 5 7)))))
    (.allIn 6 1 (.allIn 7 2 ((BoundedFormula.entry 3 6 7).imp (.allIn 5 7 (.mem 5 0)))))
  let v := ![X,N.set,h.range f,f]
  let σ (n : ℕ) := Fin.ofNat' 4 n
  have H := J.bounded φ σ v (fun i => by fin_cases i <;> assumption)
  have src : φ.holds r (v ∘ σ) := by
    constructor
    · intro x hx
      obtain ⟨i,hi,xi⟩ := s.mem_hull.1 hx
      exact ⟨i,hi,_,h.value_mem sf hi,h.entry_value sf hi,xi⟩
    · intro i hi z _ e x hx
      exact s.mem_hull.2 ⟨i,hi,h.value_eq_of_entry sf hi e ▸ hx⟩
  obtain ⟨sub,sup⟩ := H.1 src
  change ∀ x, r x (h.value j X) → ∃ i, r i (h.value j N.set) ∧ ∃ z, r z (h.value j (h.range f)) ∧ GraphEntry r (h.value j f) i z ∧ r x z at sub
  change ∀ i, r i (h.value j N.set) → ∀ z, r z (h.value j (h.range f)) → GraphEntry r (h.value j f) i z → ∀ x, r x z → r x (h.value j X) at sup
  have ωj := J.fixed_omega N nu
  have jf := J.map_function nu bu fu sf
  rw [ωj] at sub sup jf
  have value (i : M) (hi : r i N.set) : h.value (h.value j f) i = h.value f i := by
    simpa only [J.fixed_nat N nu i hi,fix i hi] using J.map_value nu bu fu sf hi
  apply h.extensional
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi,z,_,e,xz⟩ := sub _ hx
    have eqn := (h.value_eq_of_entry jf hi e).symm.trans (value _ hi)
    exact s.mem_hull.2 ⟨i,hi,eqn ▸ xz⟩
  · intro hx
    obtain ⟨i,hi,xi⟩ := s.mem_hull.1 hx
    exact sup i hi _ (h.value_mem jf hi) (h.entry_value jf hi) x (value i hi ▸ xi)

end Cotorsion.GBC.Wilson.LocalEmbedding
