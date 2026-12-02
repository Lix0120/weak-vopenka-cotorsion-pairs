import WvpCpc.GBC.ExtensionPoints
import WvpCpc.GBC.ClassSeparation

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X B E A : Fields M} {j p f g : M}

/-- If Hom(X,B) = 0, two lifts through the same extension agree. -/
theorem ExactSequence.equal_lifts (e : ExactSequence h (R 0) B E A j p)
    (hX : RightModule h R X) (hB : RightModule h R B) (hE : RightModule h R E) (hA : RightModule h R A)
    (hf : Linear h (R 0) X E f) (hg : Linear h (R 0) X E g)
    (over : ∀ x, r x (X 0) → h.value p (h.value f x) = h.value p (h.value g x))
    (zero : ∀ t, Linear h (R 0) X B t → ∀ x, r x (X 0) → h.value t x = B 1) :
    ∀ x, r x (X 0) → h.value f x = h.value g x := by
  let diff (x d : M) := r d (B 0) ∧ h.value f x = h.bin (E 2) (h.value j d) (h.value g x)
  have ex (x : M) (hx : r x (X 0)) : ∃! d, diff x d :=
    e.difference hE hA (h.value_mem hf.func hx) (h.value_mem hg.func hx) (over x hx)
  let C := {z | diff (h.first z) (h.second z)}
  have cC : C ∈ classes := by
    have cF := (h.classMap_const f).apply h h.classMap_first
    have cG := (h.classMap_const g).apply h h.classMap_first
    have cJ := (h.classMap_const j).apply h h.classMap_second
    exact h.class_conj (h.classMap_second.membership h (h.classMap_const _))
      (cF.equalizer h (((h.classMap_const (E 2)).apply h cJ).apply h cG))
  have rel (x d : M) : Rel r C x d ↔ diff x d := by simp [h.rel_iff,C]
  obtain ⟨d,cd,pick⟩ := h.choiceMap cC
  obtain ⟨_,t,ft,ev,_⟩ := cd.onSet h (X 0)
  have td (x : M) (hx : r x (X 0)) : diff x (h.value t x) := by
    rw [ev x hx]
    obtain ⟨b,hb,_⟩ := ex x hx
    exact (rel _ _).1 (pick x ⟨b,(rel x b).2 hb⟩)
  have lin : Linear h (R 0) X B t := by
    refine ⟨h.IsFunction_of_values ft (fun x hx => (td x hx).1),?_,?_⟩
    · intro x hx y hy
      have xy := h.bin_mem hX.add_func hx hy
      refine (ex _ xy).unique (td _ xy) ⟨h.bin_mem hB.add_func (td x hx).1 (td y hy).1,?_⟩
      change h.value f (h.bin (X 2) x y) = _
      rw [hf.map_add x hx y hy,e.left.map_add _ (td x hx).1 _ (td y hy).1,hg.map_add x hx y hy]
      rw [(td x hx).2,(td y hy).2]
      exact hE.interchange (h.value_mem e.left.func (td x hx).1) (h.value_mem hg.func hx)
        (h.value_mem e.left.func (td y hy).1) (h.value_mem hg.func hy)
    · intro a ha x hx
      have ax := h.bin_mem hX.smul_func ha hx
      refine (ex _ ax).unique (td _ ax) ⟨h.bin_mem hB.smul_func ha (td x hx).1,?_⟩
      change h.value f (h.bin (X 3) a x) = _
      rw [hf.map_smul a ha x hx,e.left.map_smul a ha _ (td x hx).1,hg.map_smul a ha x hx,(td x hx).2]
      exact hE.smul_add a ha _ (h.value_mem e.left.func (td x hx).1) _ (h.value_mem hg.func hx)
  intro x hx
  have eq := (td x hx).2
  rw [zero t lin x hx,e.left.map_zero h hB hE,hE.zero_add _ (h.value_mem hg.func hx)] at eq
  exact eq

end Cotorsion.GBC.InternalModule
