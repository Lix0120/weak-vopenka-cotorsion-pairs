import WvpCpc.GBC.ProductModules

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
variable {R : RingFields M} {X Y : Fields M}
noncomputable section

def constantMap (U y : M) := h.table (fun _ => y) (h.classMap_const y) h.emptySet U

theorem constantMap_value {U x : M} (y : M) (hx : r x U) : h.value (constantMap h U y) x = y :=
  h.table_val _ _ _ _ hx

theorem zero_linear (src : RightModule h R X) (tgt : RightModule h R Y) :
    Linear h (R 0) X Y (constantMap h (X 0) (Y 1)) := by
  obtain ⟨_,ht,_⟩ := h.table_function (h.classMap_const (Y 1)) h.emptySet (X 0)
  refine ⟨h.IsFunction_of_values ht (fun x hx => ?_),fun x hx y hy => ?_,fun a ha x hx => ?_⟩
  · simpa only [constantMap_value h (Y 1) hx] using (show r (h.value (constantMap h (X 0) (Y 1)) x) (Y 0) by rw [constantMap_value h _ hx]; exact tgt.zero_mem)
  · rw [constantMap_value h _ (h.bin_mem src.add_func hx hy),constantMap_value h _ hx,constantMap_value h _ hy,tgt.zero_add _ tgt.zero_mem]
  · rw [constantMap_value h _ (h.bin_mem src.smul_func ha hx),constantMap_value h _ hx,tgt.smul_zero _ ha]

theorem Linear.domRestrict {S f : M} (lin : Linear h (R 0) X Y f) (cl : Closed (h:=h) S R X) :
    Linear h (R 0) (submodule h R X S) Y (h.restrict f S) := by
  refine ⟨h.restrict_function (fun _ hx => h.value_mem lin.func (cl.subset _ hx)),fun x hx y hy => ?_,fun a ha x hx => ?_⟩
  · change r x S at hx
    change r y S at hy
    change h.value (h.restrict f S) (h.bin (h.restrictBin (X 2) S S) x y) = _
    rw [h.restrictBin_value _ hx hy,h.restrict_value _ (cl.add_mem _ hx _ hy),h.restrict_value _ hx,h.restrict_value _ hy,lin.map_add _ (cl.subset _ hx) _ (cl.subset _ hy)]
  · change r x S at hx
    change h.value (h.restrict f S) (h.bin (h.restrictBin (X 3) (R 0) S) a x) = _
    rw [h.restrictBin_value _ ha hx,h.restrict_value _ (cl.smul_mem _ ha _ hx),h.restrict_value _ hx,lin.map_smul _ ha _ (cl.subset _ hx)]

private theorem equalizer_exists (U f g : M) : ∃ S, ∀ x, r x S ↔ r x U ∧ h.value f x = h.value g x := by
  let p : SetFormula 0 := .eq (.app (.var 1) (.var 0)) (.app (.var 2) (.var 0))
  let σ : ℕ → Expr (Fin 3) := fun n => .var (match n with | 0 => 0 | 1 => 1 | _ => 2)
  obtain ⟨S,hS⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![f,g] U
  exact ⟨S,fun x => (hS x).trans (and_congr_right (fun _ => SetFormula.realize_compile h _ _ _ _))⟩

def equalizerCarrier (U f g : M) := (equalizer_exists h U f g).choose
theorem mem_equalizer {U f g x : M} : r x (equalizerCarrier h U f g) ↔ r x U ∧ h.value f x = h.value g x := (equalizer_exists h U f g).choose_spec x

theorem equalizer_closed (src : RightModule h R X) (tgt : RightModule h R Y) {f g : M} (hf : Linear h (R 0) X Y f) (hg : Linear h (R 0) X Y g) :
    Closed (h:=h) (equalizerCarrier h (X 0) f g) R X := by
  refine ⟨fun _ hx => ((mem_equalizer h).1 hx).1,(mem_equalizer h).2 ⟨src.zero_mem,(hf.map_zero h src tgt).trans (hg.map_zero h src tgt).symm⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨hx,ex⟩ := (mem_equalizer h).1 hx
    obtain ⟨hy,ey⟩ := (mem_equalizer h).1 hy
    exact (mem_equalizer h).2 ⟨h.bin_mem src.add_func hx hy,by rw [hf.map_add _ hx _ hy,hg.map_add _ hx _ hy,ex,ey]⟩
  · intro a ha x hx
    obtain ⟨hx,ex⟩ := (mem_equalizer h).1 hx
    exact (mem_equalizer h).2 ⟨h.bin_mem src.smul_func ha hx,by rw [hf.map_smul _ ha _ hx,hg.map_smul _ ha _ hx,ex]⟩

/-- Pulling a short exact sequence back along a linear map preserves its kernel. -/
theorem pullback_exact_points (ring : RingAxioms h R) {B E A V : Fields M} (hB : RightModule h R B) (hE : RightModule h R E)
    (hA : RightModule h R A) (hV : RightModule h R V) {j p f : M} (seq : ExactSequence h (R 0) B E A j p) (hf : Linear h (R 0) V A f) :
    ∃ (H : Fields M) (i q g : M), RightModule h R H ∧ ExactSequence h (R 0) B H V i q ∧ Linear h (R 0) H E g ∧
      (∀ t, r t (H 0) → h.value p (h.value g t) = h.value f (h.value q t)) ∧
      (∀ b, r b (B 0) → h.value g (h.value i b) = h.value j b) ∧
      ∀ e, r e (E 0) → ∀ v, r v (V 0) → h.value p e = h.value f v →
        ∃! z, r z (H 0) ∧ h.value g z = e ∧ h.value q z = v := by
  obtain ⟨P⟩ := product_exists ring hE hV
  let a := h.compose P.fst p
  let b := h.compose P.snd f
  let S := equalizerCarrier h (P.obj 0) a b
  have cl : Closed (h:=h) S R P.obj := equalizer_closed h P.module hA (P.fst_linear.compose h P.module seq.right) (P.snd_linear.compose h P.module hf)
  have criterion {t : M} : r t S ↔ r t (P.obj 0) ∧ h.value p (h.value P.fst t) = h.value f (h.value P.snd t) := by
    rw [show S = equalizerCarrier h (P.obj 0) a b from rfl,mem_equalizer h]
    exact and_congr_right fun ht => by simp only [a,b,h.compose_value P.fst_linear.func ht,h.compose_value P.snd_linear.func ht]
  obtain ⟨i,⟨hi,ei⟩,_⟩ := P.lift B hB j (constantMap h (B 0) (V 1)) seq.left (zero_linear h hB hV)
  have ei' (x : M) (hx : r x (B 0)) : h.value P.fst (h.value i x) = h.value j x ∧ h.value P.snd (h.value i x) = V 1 :=
    ⟨(ei _ hx).1,(ei _ hx).2.trans (constantMap_value h _ hx)⟩
  have into (x : M) (hx : r x (B 0)) : r (h.value i x) S := by
    refine criterion.2 ⟨h.value_mem hi.func hx,?_⟩
    rw [(ei' _ hx).1,(ei' _ hx).2,hf.map_zero h hV hA]
    exact (seq.exact _ (h.value_mem seq.left.func hx)).2 ⟨x,hx,rfl⟩
  let H := submodule h R P.obj S
  let q := h.restrict P.snd S
  let g := h.restrict P.fst S
  refine ⟨H,i,q,g,cl.module ring P.module,⟨hi.codRestrict into,P.snd_linear.domRestrict h cl,?_,?_,?_⟩,P.fst_linear.domRestrict h cl,?_,?_,?_⟩
  · intro x hx y hy e
    exact seq.injective _ hx _ hy (((ei' _ hx).1).symm.trans ((congrArg _ e).trans (ei' _ hy).1))
  · intro v hv
    obtain ⟨x,hx,ex⟩ := seq.surjective _ (h.value_mem hf.func hv)
    obtain ⟨t,⟨ht,et,ev⟩,_⟩ := P.point x hx v hv
    have en : r t S := criterion.2 ⟨ht,by rw [et,ev,ex]⟩
    exact ⟨t,en,(h.restrict_value _ en).trans ev⟩
  · intro t ht
    change r t S at ht
    obtain ⟨htP,comm⟩ := criterion.1 ht
    change h.value (h.restrict P.snd S) t = V 1 ↔ _
    rw [h.restrict_value _ ht]
    constructor
    · intro et
      have z := comm.trans ((congrArg (h.value f) et).trans (hf.map_zero h hV hA))
      obtain ⟨x,hx,ex⟩ := (seq.exact _ (h.value_mem P.fst_linear.func htP)).1 z
      exact ⟨x,hx,(P.point _ (h.value_mem P.fst_linear.func htP) _ hV.zero_mem).unique
        ⟨h.value_mem hi.func hx,(ei' _ hx).1.trans ex,(ei' _ hx).2⟩ ⟨htP,rfl,et⟩⟩
    · rintro ⟨x,hx,rfl⟩
      exact (ei' _ hx).2
  · intro t ht
    change r t S at ht
    change h.value p (h.value (h.restrict P.fst S) t) = h.value f (h.value (h.restrict P.snd S) t)
    rw [h.restrict_value _ ht,h.restrict_value _ ht]
    exact (criterion.1 ht).2

  · intro b hb
    exact (h.restrict_value _ (into b hb)).trans (ei' _ hb).1
  · intro e he v hv ev
    obtain ⟨t,⟨ht,ef,es⟩,uniq⟩ := P.point e he v hv
    have mem : r t S := criterion.2 ⟨ht,by rw [ef,es,ev]⟩
    exact ⟨t,⟨mem,(h.restrict_value _ mem).trans ef,(h.restrict_value _ mem).trans es⟩,fun u hu =>
      uniq u ⟨(criterion.1 hu.1).1,(h.restrict_value _ hu.1).symm.trans hu.2.1,(h.restrict_value _ hu.1).symm.trans hu.2.2⟩⟩

theorem pullback_exact (ring : RingAxioms h R) {B E A V : Fields M} (hB : RightModule h R B) (hE : RightModule h R E)
    (hA : RightModule h R A) (hV : RightModule h R V) {j p f : M} (seq : ExactSequence h (R 0) B E A j p) (hf : Linear h (R 0) V A f) :
    ∃ (H : Fields M) (i q g : M), RightModule h R H ∧ ExactSequence h (R 0) B H V i q ∧ Linear h (R 0) H E g ∧
      ∀ t, r t (H 0) → h.value p (h.value g t) = h.value f (h.value q t) := by
  obtain ⟨H,i,q,g,mH,ex,lin,comm,_,_⟩ := pullback_exact_points h ring hB hE hA hV seq hf
  exact ⟨H,i,q,g,mH,ex,lin,comm⟩

/-- If Ext¹(V,B) = 0, every map from V lifts through a short exact sequence with kernel B. -/
theorem lift_of_orthogonal (C : Fin 2 → Set M) (ring : RingAxioms h R) {B E A V : Fields M} (hB : RightModule h R B) (hE : RightModule h R E)
    (hA : RightModule h R A) (hV : RightModule h R V) (orth : Orthogonal h C R V B) {j p f : M} (seq : ExactSequence h (R 0) B E A j p)
    (hf : Linear h (R 0) V A f) : ∃ g, Linear h (R 0) V E g ∧ ∀ x, r x (V 0) → h.value p (h.value g x) = h.value f x := by
  obtain ⟨H,i,q,t,hm,sh,ht,co⟩ := pullback_exact h ring hB hE hA hV seq hf
  obtain ⟨s,hs,es⟩ := (hasSection_iff h C).1 (orth H ((isModule_iff_rightModule h C R H).2 hm) i q ((shortExact_iff h C).2 sh))
  exact ⟨h.compose s t,hs.compose h hV ht,fun x hx => by rw [h.compose_value hs.func hx,co _ (h.value_mem hs.func hx),es x hx]⟩

end
end Cotorsion.GBC.InternalModule
