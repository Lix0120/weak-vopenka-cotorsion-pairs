import WvpCpc.GBC.ISPHereditary
import WvpCpc.GBC.ISPGuessing
import WvpCpc.GBC.FiniteArguments

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material DirectedSet
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The stationary guessing-model formulation of ISP, with internal unboundedness as in Krueger, Corollary 1.5. -/
def ISP (N : NaturalNumbers h) (μ : M) := ∀ θ, OrdinalIn r θ → (∀ k, r k θ → ¬CardLE h θ k) →
  MaterialIneffable.Regular h θ → SubsetOf r μ θ → ∀ A, (∀ x, r x A ↔ Hereditary h θ x) →
  ∀ p, r p A → ∀ f, IsFunction r (N.words A) (h.powerSet A) f → (∀ l, r l (N.words A) → Small h μ (h.value f l)) →
  ∃ U, Small h μ U ∧ SubsetOf r U A ∧ r p U ∧
    (∀ l, r l (N.words U) → SubsetOf r (h.value f l) U) ∧ Guessing N U

/-- The club of sets closed under any prescribed binary operation with countable values. -/
theorem ISP.close_binary {N : NaturalNumbers h} {μ θ A p : M} (isp : ISP N μ) (inf : r N.set μ)
    (ot : OrdinalIn r θ) (initial : ∀ k, r k θ → ¬CardLE h θ k) (regular : MaterialIneffable.Regular h θ)
    (size : SubsetOf r μ θ) (hered : ∀ x, r x A ↔ Hereditary h θ x) (mp : r p A)
    (F : M → M) (cf : h.ClassMap F) (count : ∀ z, CardLE h (F z) N.set) :
    ∃ U, Small h μ U ∧ SubsetOf r U A ∧ r p U ∧ Guessing N U ∧
      ∀ x, r x U → ∀ y, r y U → ∀ z, r z (F (h.opair x y)) → r z A → r z U := by
  let args (s : M) := h.opair (h.value s (h.natOrdinal 0)) (h.value s (h.natOrdinal 1))
  let ca : h.ClassMap args := (h.classMap_id.apply h (h.classMap_const _)).pair h (h.classMap_id.apply h (h.classMap_const _))
  let op (s : M) := h.interSet (F (args s)) A
  have co : h.ClassMap op := h.classMap_interSet (ca.comp h cf) (h.classMap_const A)
  obtain ⟨_,f,ff,ev,_⟩ := co.onSet h (N.words A)
  have fn := h.IsFunction_of_values ff (Z:=h.powerSet A) (fun l ml => ev _ ml ▸ (h.mem_powerSet _ _).2 (fun _ m => (h.mem_interSet.1 m).2))
  obtain ⟨U,small,sub,pu,closed,gs⟩ := isp θ ot initial regular size A hered p mp f fn
    (fun l ml => ⟨_,inf,ev _ ml ▸ (CardLE.of_subset (fun _ m => (h.mem_interSet.1 m).1)).trans (count _)⟩)
  refine ⟨U,small,sub,pu,gs,?_⟩
  intro x ux y uy z mz za
  let t := ![x,y]
  let l := h.finFunction t
  have mu (i : Fin 2) : r (t i) U := by fin_cases i <;> assumption
  have mm (i : Fin 2) : r (t i) A := sub _ (mu i)
  have ma : r l (N.words A) := N.mem_words.2 ⟨_,N.succ (N.succ N.zero),h.finFunction_function mm⟩
  have mw : r l (N.words U) := N.mem_words.2 ⟨_,N.succ (N.succ N.zero),h.finFunction_function mu⟩
  apply closed _ mw z
  rw [ev _ ma]
  have xy : args l=h.opair x y := congrArg₂ h.opair (h.finFunction_value mm (0 : Fin 2)) (h.finFunction_value mm (1 : Fin 2))
  exact h.mem_interSet.2 ⟨xy ▸ mz,za⟩

end
end Cotorsion.GBC.Wilson
