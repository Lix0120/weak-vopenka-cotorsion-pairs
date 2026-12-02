import WvpCpc.GBC.LimitSections

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X Y : Fields M} {f : M}

/-- An internal bijective linear map has an internal linear inverse. -/
theorem Linear.inverse (hX : RightModule h R X) (hY : RightModule h R Y) (lin : Linear h (R 0) X Y f)
    (onto : ∀ y, r y (Y 0) → ∃ x, r x (X 0) ∧ h.value f x = y)
    (one : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value f x = h.value f y → x = y) :
    ∃ g, Linear h (R 0) Y X g ∧ (∀ x, r x (X 0) → h.value g (h.value f x) = x) ∧ ∀ y, r y (Y 0) → h.value f (h.value g y) = y := by
  have eq := lin.quotientByKernel hX hY onto
  obtain ⟨g,⟨hg,ev⟩,_⟩ := eq.desc hX (kernel_closed h hX hY lin) hX (Linear.identity h X hX) (fun x hx => by
    obtain ⟨hx,ez⟩ := (mem_kernelCarrier h).1 hx
    exact (h.identity_value hx).trans (one _ hx _ hX.zero_mem (ez.trans (lin.map_zero h hX hY).symm)))
  have gf (x : M) (hx : r x (X 0)) := (ev x hx).trans (h.identity_value hx)
  exact ⟨g,hg,gf,fun y hy => by obtain ⟨x,hx,rfl⟩ := onto _ hy; exact congrArg (h.value f) (gf _ hx)⟩

namespace Cofiltration.Pushouts
variable {η : M} {T : Cofiltration h R η} {E A : Fields M} {j p : M}
variable (P : Pushouts T E A j p) (hE : RightModule h R E) (hA : RightModule h R A) (seq : ExactSequence h (R 0) (T.K η) E A j p)

include hA in
theorem zero_section : ∃ f, P.SectionAt h.emptySet f := by
  let Q := P.stage h.emptySet T.zero_le
  have hK := T.module h.emptySet T.zero_le
  have hQ := Q.quotient_spec.module
  obtain ⟨f,hf,_,ef⟩ := Q.exact.right.inverse hQ hA Q.exact.surjective (fun x hx y hy eq => by
    obtain ⟨d,⟨hd,ed⟩,_⟩ := Q.exact.difference hQ hA hx hy eq
    rw [T.zero _ hd,Q.exact.left.map_zero h hK hQ,hQ.zero_add _ hy] at ed
    exact ed)
  exact ⟨f,hf,ef⟩

include hE hA seq in
theorem successor_section (C : Fin 2 → Set M) (ring : RingAxioms h R) (step : T.Step C A) {i f : M} (iη : r i η) (sf : P.SectionAt i f) :
    ∃ g, P.SectionAt (h.successor i) g ∧ ∀ x, r x (A 0) → h.value (P.map i (h.successor i)) (h.value g x) = h.value f x := by
  have is : r i (h.successor i) := (h.mem_successor _ _).2 (Or.inl rfl)
  have m := P.map_spec hE seq (T.successor_le iη) (Or.inl is)
  obtain ⟨B,k,hB,orth,short⟩ := step i iη
  have exact' := m.exact hB (T.module i (Or.inl iη)) hA short
  obtain ⟨g,hg,eg⟩ := lift_of_orthogonal h C ring hB (P.stage _ (T.successor_le iη)).quotient_spec.module (P.stage _ (Or.inl iη)).quotient_spec.module hA orth exact' sf.1
  exact ⟨g,⟨hg,fun x hx => (m.on_target _ (h.value_mem hg.func hx)).symm.trans ((congrArg _ (eg x hx)).trans (sf.2 x hx))⟩,eg⟩

include hE hA seq in
theorem section_of_top {f : M} (sf : P.SectionAt η f) :
    ∃ g, Linear h (R 0) A E g ∧ ∀ x, r x (A 0) → h.value p (h.value g x) = x := by
  let Q := P.stage η (Or.inr rfl)
  have hK := T.module η (Or.inr rfl)
  have cl := (kernel_closed h hK hK (T.linear η η (Or.inr rfl) (Or.inr rfl))).image hK hE seq.left
  obtain ⟨g,⟨hg,eg⟩,_⟩ := Q.quotient_spec.desc hE cl hE (Linear.identity h E hE) (fun x hx => by
    obtain ⟨b,hb,rfl⟩ := h.mem_image.1 hx
    obtain ⟨hb,eb⟩ := (mem_kernelCarrier h).1 hb
    change h.value (T.transition (h.opair η η)) b = T.K η 1 at eb
    rw [T.id η (Or.inr rfl),h.identity_value hb] at eb
    exact (h.identity_value (h.value_mem seq.left.func hb)).trans ((congrArg (h.value j) eb).trans (seq.left.map_zero h hK hE)))
  have eg' (x : M) (hx : r x (Q.obj 0)) : h.value p (h.value g x) = h.value Q.projection x := by
    obtain ⟨y,hy,rfl⟩ := Q.quotient_spec.onto x hx
    exact ((congrArg (h.value p) ((eg _ hy).trans (h.identity_value hy))).trans (Q.right_comm _ hy).symm)
  exact ⟨h.compose f g,sf.1.compose h hA hg,fun x hx => (congrArg (h.value p) (h.compose_value sf.1.func hx)).trans ((eg' _ (h.value_mem sf.1.func hx)).trans (sf.2 x hx))⟩

end Cofiltration.Pushouts
end Cotorsion.GBC.InternalModule
