import WvpCpc.GBC.PushoutContinuity

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace Model
variable (h)
theorem map_of_indexed_equations (X Y I : M) {u v : M → M} (hu : h.ClassMap u) (hv : h.ClassMap v)
    (ex : ∀ x, r x X → ∃! y, r y Y ∧ ∀ i, r i I → u (h.opair (h.opair x y) i) = v (h.opair (h.opair x y) i)) :
    ∃ f, IsFunction r X Y f ∧ ∀ x, r x X → ∀ i, r i I → u (h.opair (h.opair x (h.value f x)) i) = v (h.opair (h.opair x (h.value f x)) i) := by
  let w := Expr.var (A := ℕ)
  let φ : SetFormula 1 := .allIn 3 (w 2) (.pred 0 (.pair (.pair (w 1) (w 0)) (w 3)))
  let σ : ℕ → Expr (Fin 3) := fun n => .var (match n with | 0 => 0 | 1 => 1 | _ => 2)
  apply h.map_of_relation X Y _ ex
  apply h.graph_of_formula φ (fun _ => {z | u z = v z}) (fun _ => hu.equalizer h hv) σ ![I]
  intro x y
  rfl
end Model
namespace InternalModule
variable {R : RingFields M} {η : M} {T : Cofiltration h R η} {E A : Fields M} {j p : M}
namespace Cofiltration.Pushouts
variable (P : Pushouts T E A j p) (hE : RightModule h R E) (hA : RightModule h R A) (seq : ExactSequence h (R 0) (T.K η) E A j p)
def SectionAt (a f : M) := Linear h (R 0) A (P.obj a) f ∧ ∀ x, r x (A 0) → h.value (P.proj a) (h.value f x) = x
def Compatible (s a f : M) := ∀ i, r i a → ∀ x, r x (A 0) → h.value (P.map i a) (h.value f x) = h.value (h.value s i) x

include hE hA seq
theorem limit_section {a : M} (aη : OrdLE r a η) (nz : a ≠ h.emptySet) (lim : h.successor (h.unionSet a) ≠ a)
    (s : M) (mem : ∀ i, r i a → P.SectionAt i (h.value s i)) (co : ∀ i, r i a → P.Compatible s i (h.value s i)) :
    ∃ f, P.SectionAt a f ∧ P.Compatible s a f := by
  have ex (x : M) (hx : r x (A 0)) : ∃! y, r y (P.obj a 0) ∧ ∀ i, r i a → h.value (P.map i a) y = h.value (h.value s i) x := by
    obtain ⟨_,d,_,ed,_⟩ := (((h.classMap_const s).apply h h.classMap_id).apply h (h.classMap_const x)).onSet h a
    change ∀ i, r i a → h.value d i = h.value (h.value s i) x at ed
    have H := P.realizes hE hA seq aη nz lim d (fun i hi => by rw [ed _ hi]; exact h.value_mem (mem _ hi).1.func hx)
      (fun i hi k ki => by rw [ed _ hi,ed _ ((aη.ordinal T.ordinal).1 _ hi _ ki)]; exact co i hi k ki x hx)
    obtain ⟨y,hy,uy⟩ := H
    exact ⟨y,⟨hy.1,fun i hi => (hy.2 i hi).trans (ed i hi)⟩,fun z hz => uy z ⟨hz.1,fun i hi => (hz.2 i hi).trans (ed i hi).symm⟩⟩
  have m := (h.classMap_second.pair h (h.classMap_const a)).comp h P.map_class
  have u := m.apply h (h.classMap_first.comp h h.classMap_second)
  have v := ((h.classMap_const s).apply h h.classMap_second).apply h (h.classMap_first.comp h h.classMap_first)
  obtain ⟨f,hf,ef⟩ := h.map_of_indexed_equations (A 0) (P.obj a 0) a u v (fun x hx => by
    simpa [Function.comp] using ex x hx)
  have ef' (x : M) (hx : r x (A 0)) (i : M) (hi : r i a) : h.value (P.map i a) (h.value f x) = h.value (h.value s i) x := by simpa [Function.comp] using ef x hx i hi
  have hy := (P.stage a aη).quotient_spec.module
  refine ⟨f,⟨⟨hf,fun x hx y hY => ?_,fun z hz x hx => ?_⟩,fun x hx => ?_⟩,fun i hi x hx => ef' x hx i hi⟩
  · apply P.ext_points hE hA seq aη nz lim (h.value_mem hf (h.bin_mem hA.add_func hx hY)) (h.bin_mem hy.add_func (h.value_mem hf hx) (h.value_mem hf hY))
    intro i hi
    have ar := (P.map_spec hE seq aη (Or.inl hi)).linear
    exact (ef' _ (h.bin_mem hA.add_func hx hY) i hi).trans (((mem _ hi).1.map_add x hx y hY).trans
      ((congrArg₂ (h.bin (P.obj i 2)) (ef' x hx i hi).symm (ef' y hY i hi).symm).trans (ar.map_add _ (h.value_mem hf hx) _ (h.value_mem hf hY)).symm))
  · apply P.ext_points hE hA seq aη nz lim (h.value_mem hf (h.bin_mem hA.smul_func hz hx)) (h.bin_mem hy.smul_func hz (h.value_mem hf hx))
    intro i hi
    have ar := (P.map_spec hE seq aη (Or.inl hi)).linear
    exact (ef' _ (h.bin_mem hA.smul_func hz hx) i hi).trans (((mem _ hi).1.map_smul z hz x hx).trans
      ((congrArg (h.bin (P.obj i 3) z) (ef' x hx i hi).symm).trans (ar.map_smul z hz _ (h.value_mem hf hx)).symm))
  · have za := h.empty_mem_ordinal (aη.ordinal T.ordinal) nz
    have mz := P.map_spec hE seq aη (Or.inl za)
    exact (mz.on_target _ (h.value_mem hf hx)).symm.trans ((congrArg _ (ef' x hx _ za)).trans ((mem _ za).2 _ hx))

end Cofiltration.Pushouts
end InternalModule
end Cotorsion.GBC
