import WvpCpc.GBC.ExtensionFormula

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M}
noncomputable section

/-- The quotient by the image of an internal monomorphism. -/
theorem cokernel_exact (ring : RingAxioms h R) {X Y : Fields M} (hX : RightModule h R X) (hY : RightModule h R Y) {j : M}
    (lin : Linear h (R 0) X Y j) (inj : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value j x = h.value j y → x = y) :
    ∃ Q : Fields M, ∃ p, RightModule h R Q ∧ ExactSequence h (R 0) X Y Q j p := by
  have cl : Closed (h:=h) (X 0) R X := ⟨fun _ hx => hx,hX.zero_mem,fun _ hx _ hy => h.bin_mem hX.add_func hx hy,fun _ ha _ hx => h.bin_mem hX.smul_func ha hx⟩
  have im := cl.image hX hY lin
  obtain ⟨Q,p,q⟩ := im.quotient_exists ring hY
  exact ⟨Q,p,q.module,lin,q.linear,inj,q.onto,fun _ hx => (q.kernel hY im hx).trans h.mem_image⟩

/-- The right Ext-orthogonal of an internal module is closed under extensions. -/
theorem orthogonal_extension (C : Fin 2 → Set M) (ring : RingAxioms h R) {V B K D : Fields M}
    (hV : RightModule h R V) (hB : RightModule h R B) (hK : RightModule h R K) (hD : RightModule h R D) {l t : M}
    (s : ExactSequence h (R 0) B K D l t) (oB : Orthogonal h C R V B) (oD : Orthogonal h C R V D) : Orthogonal h C R V K := by
  intro E mE j p ex
  have hE := (isModule_iff_rightModule h C R E).1 mE
  have sh := (shortExact_iff h C).1 ex
  obtain ⟨P⟩ := extensionAlong_exists ring hK hE hV hD sh s.right s.surjective
  have hP := P.quotient_spec.module
  have cl := (kernel_closed h hK hD s.right).image hK hE sh.left
  have sq : ExactSequence h (R 0) B E P.obj (h.compose l j) P.quotient := by
    refine ⟨s.left.compose h hB sh.left,P.quotient_spec.linear,fun x hx y hy eq => ?_,P.quotient_spec.onto,fun x hx => ?_⟩
    · rw [h.compose_value s.left.func hx,h.compose_value s.left.func hy] at eq
      exact s.injective _ hx _ hy (sh.injective _ (h.value_mem s.left.func hx) _ (h.value_mem s.left.func hy) eq)
    · rw [P.quotient_spec.kernel hE cl hx]
      constructor
      · intro H
        obtain ⟨k,hk,ek⟩ := h.mem_image.1 H
        obtain ⟨hk,ze⟩ := (mem_kernelCarrier h).1 hk
        obtain ⟨b,hb,eb⟩ := (s.exact k hk).1 ze
        exact ⟨b,hb,(h.compose_value s.left.func hb).trans ((congrArg _ eb).trans ek)⟩
      · rintro ⟨b,hb,rfl⟩
        exact h.mem_image.2 ⟨_,(mem_kernelCarrier h).2 ⟨h.value_mem s.left.func hb,(s.exact _ (h.value_mem s.left.func hb)).2 ⟨b,hb,rfl⟩⟩,(h.compose_value s.left.func hb).symm⟩
  obtain ⟨f,hf,ef⟩ := (hasSection_iff h C).1 (oD _ ((isModule_iff_rightModule h C R _).2 hP) _ _ ((shortExact_iff h C).2 P.exact))
  obtain ⟨g,hg,eg⟩ := lift_of_orthogonal h C ring hB hE hP hV oB sq hf
  exact (hasSection_iff h C).2 ⟨g,hg,fun x hx => (P.right_comm _ (h.value_mem hg.func hx)).symm.trans ((congrArg _ (eg x hx)).trans (ef x hx))⟩

/-- The two kernel sequences of a pullback of internal epimorphisms. -/
theorem pullback_sequences (ring : RingAxioms h R) {B E Q X V : Fields M}
    (hB : RightModule h R B) (hE : RightModule h R E) (hQ : RightModule h R Q) (hX : RightModule h R X) (hV : RightModule h R V)
    {i p j f : M} (se : ExactSequence h (R 0) B E Q i p) (sv : ExactSequence h (R 0) X V Q j f) :
    ∃ (H : Fields M) (l q k g : M), RightModule h R H ∧ ExactSequence h (R 0) B H V l q ∧ ExactSequence h (R 0) X H E k g := by
  obtain ⟨H,l,q,g,hH,sh,hg,comm,_,points⟩ := pullback_exact_points h ring hB hE hQ hV se sv.right
  let S (x y : M) := h.value g y = E 1 ∧ h.value q y = h.value j x
  let w := Expr.var (A := ℕ)
  let φ : SetFormula 0 := .conj (.eq (.app (w 2) (w 0)) (w 3)) (.eq (.app (w 4) (w 0)) (.app (w 5) (w 1)))
  let σ : ℕ → Expr (Fin 6) := fun i => .var (if hi : i < 6 then ⟨i,hi⟩ else 0)
  have memS := h.graph_of_formula φ Fin.elim0 (fun i => Fin.elim0 i) σ ![g,E 1,q,j] S (fun _ _ => Iff.rfl)
  have ep (x : M) (hx : r x (X 0)) : h.value p (E 1) = h.value f (h.value j x) :=
    (se.right.map_zero h hE hQ).trans ((sv.exact _ (h.value_mem sv.left.func hx)).2 ⟨x,hx,rfl⟩).symm
  obtain ⟨k,hk,ek⟩ := h.map_of_relation (X 0) (H 0) memS (fun x hx => points _ hE.zero_mem _ (h.value_mem sv.left.func hx) (ep x hx))
  have ext {s t : M} (hs : r s (H 0)) (ht : r t (H 0)) (eg : h.value g s = h.value g t) (eq : h.value q s = h.value q t) : s = t :=
    (points _ (h.value_mem hg.func ht) _ (h.value_mem sh.right.func ht) (comm _ ht)).unique ⟨hs,eg,eq⟩ ⟨ht,rfl,rfl⟩
  have lin : Linear h (R 0) X H k := by
    refine ⟨hk,fun x hx y hy => ext (h.value_mem hk (h.bin_mem hX.add_func hx hy)) (h.bin_mem hH.add_func (h.value_mem hk hx) (h.value_mem hk hy)) ?_ ?_,
      fun a ha x hx => ext (h.value_mem hk (h.bin_mem hX.smul_func ha hx)) (h.bin_mem hH.smul_func ha (h.value_mem hk hx)) ?_ ?_⟩
    · rw [(ek _ (h.bin_mem hX.add_func hx hy)).1,hg.map_add _ (h.value_mem hk hx) _ (h.value_mem hk hy),(ek _ hx).1,(ek _ hy).1,hE.zero_add _ hE.zero_mem]
    · rw [(ek _ (h.bin_mem hX.add_func hx hy)).2,sv.left.map_add _ hx _ hy,sh.right.map_add _ (h.value_mem hk hx) _ (h.value_mem hk hy),(ek _ hx).2,(ek _ hy).2]
    · rw [(ek _ (h.bin_mem hX.smul_func ha hx)).1,hg.map_smul _ ha _ (h.value_mem hk hx),(ek _ hx).1,hE.smul_zero _ ha]
    · rw [(ek _ (h.bin_mem hX.smul_func ha hx)).2,sv.left.map_smul _ ha _ hx,sh.right.map_smul _ ha _ (h.value_mem hk hx),(ek _ hx).2]
  refine ⟨H,l,q,k,g,hH,sh,lin,hg,fun x hx y hy e => ?_,fun e he => ?_,fun z hz => ?_⟩
  · exact sv.injective _ hx _ hy ((ek _ hx).2.symm.trans ((congrArg _ e).trans (ek _ hy).2))
  · obtain ⟨v,hv,ev⟩ := sv.surjective _ (h.value_mem se.right.func he)
    obtain ⟨t,ht,et,_⟩ := (points e he v hv ev.symm).exists
    exact ⟨t,ht,et⟩
  · constructor
    · intro eg
      have zero := (comm z hz).symm.trans ((congrArg (h.value p) eg).trans (se.right.map_zero h hE hQ))
      obtain ⟨x,hx,ex⟩ := (sv.exact _ (h.value_mem sh.right.func hz)).1 zero
      exact ⟨x,hx,ext (h.value_mem hk hx) hz ((ek _ hx).1.trans eg.symm) ((ek _ hx).2.trans ex)⟩
    · rintro ⟨x,hx,rfl⟩
      exact (ek x hx).1

end
end Cotorsion.GBC.InternalModule
