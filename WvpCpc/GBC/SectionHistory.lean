import WvpCpc.GBC.LimitSections

namespace Cotorsion.GBC.InternalModule.Cofiltration.Pushouts
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {η : M} {T : Cofiltration h R η} {E A : Fields M} {j p : M}
variable (P : Pushouts T E A j p)
noncomputable section

def SectionHistory : Set M := {z | ∃ s f, z = h.opair s f ∧
  (OrdLE r (h.domain s) η → P.SectionAt (h.domain s) f ∧ P.Compatible s (h.domain s) f)}

theorem rel_history {s f : M} : Rel r P.SectionHistory s f ↔
    (OrdLE r (h.domain s) η → P.SectionAt (h.domain s) f ∧ P.Compatible s (h.domain s) f) := by
  rw [h.rel_iff]
  exact ⟨fun ⟨s',f',e,H⟩ => by obtain ⟨rfl,rfl⟩ := h.opair_inj e; exact H,fun H => ⟨s,f,rfl,H⟩⟩

private theorem eta4 (X : Fields M) : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl

theorem sectionHistory_mem : P.SectionHistory ∈ classes := by
  let w := Expr.var (A := ℕ)
  let eg (k : Fin 7) (arg : Expr ℕ) (n : ℕ) (p : SetFormula 7) := SetFormula.ex n (.conj (.pred k (.pair arg (w n))) p)
  let φ : SetFormula 7 := eg 0 (w 1) 8 (.imp (.disj (.mem (w 8) (w 2)) (.eq (w 8) (w 2)))
    (eg 1 (w 8) 9 (eg 2 (w 8) 10 (eg 3 (w 8) 11 (eg 4 (w 8) 12 (eg 5 (w 8) 13 (AlgebraFormula.conjunction [
      AlgebraFormula.linear.call [w 3,w 4,w 5,w 6,w 7,w 9,w 10,w 11,w 12,w 0],
      .allIn 14 (w 4) (.eq (.app (w 13) (.app (w 0) (w 14))) (w 14)),
      .allIn 14 (w 8) (eg 6 (.pair (w 14) (w 8)) 15 (.allIn 16 (w 4) (.eq (.app (w 15) (.app (w 0) (w 16))) (.app (.app (w 1) (w 14)) (w 16)))))])))))))
  let K := ![h.classGraph h.domain,h.classGraph (fun i => P.obj i 0),h.classGraph (fun i => P.obj i 1),
    h.classGraph (fun i => P.obj i 2),h.classGraph (fun i => P.obj i 3),h.classGraph P.proj,h.classGraph (fun z => P.map (h.first z) (h.second z))]
  let σ : ℕ → Expr (Fin 8) := fun i => .var (if hi : i < 8 then ⟨i,hi⟩ else 0)
  apply h.graph_of_formula φ K (fun i => by fin_cases i <;> first | exact h.classMap_domain | exact P.obj_class _ | exact P.proj_class | exact P.map_class) σ ![η,R 0,A 0,A 1,A 2,A 3]
  intro s f
  have pairMem (g : M → M) (x y : M) : h.opair x y ∈ h.classGraph g ↔ y = g x := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [φ,eg,AlgebraFormula.conjunction,SetFormula.allIn,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,Function.update,w,σ,K,pairMem,SectionAt,Compatible,OrdLE,eta4]
  change ((r (h.domain s) η ∨ h.domain s = η) → ∃ u, h.opair (h.domain s) u ∈ h.classGraph P.proj ∧
    Linear h (R 0) ![A 0,A 1,A 2,A 3] (P.obj (h.domain s)) f ∧ (∀ x, r x (A 0) → h.value u (h.value f x) = x) ∧
      ∀ i, r i (h.domain s) → ∃ v, h.opair (h.opair i (h.domain s)) v ∈ h.classGraph (fun z => P.map (h.first z) (h.second z)) ∧
        ∀ x, r x (A 0) → h.value v (h.value f x) = h.value (h.value s i) x) ↔ _
  simp [pairMem,eta4,and_assoc]

theorem previous_section {a s i : M} (ha : OrdinalIn r a) (aη : OrdLE r a η) (hs : History r P.SectionHistory a s) (hi : r i a) :
    P.SectionAt i (h.value s i) ∧ P.Compatible s i (h.value s i) := by
  obtain ⟨t,ht,et⟩ := hs.2.2 i hi _ (h.history_entry hs hi)
  have H := P.rel_history.1 et
  rw [h.history_domain (h.restriction_history ha hs hi ht)] at H
  obtain ⟨mem,co⟩ := H (OrdLE.trans (Or.inl hi) aη T.ordinal)
  exact ⟨mem,fun k hk x hx => (co k hk x hx).trans (congrArg (fun u => h.value u x) (h.history_restrict_value ha hs hi ht hk))⟩

end
end Cotorsion.GBC.InternalModule.Cofiltration.Pushouts
