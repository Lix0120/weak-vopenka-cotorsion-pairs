import WvpCpc.GBC.RelationalAffineSection

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ : M} (P : T.ChartAt κ)
noncomputable section

def zeroTranslations (F : L.Presheaf) (k : Coefficients h) (z : M) : P.Translations F k z where
  shift i _ := zero k (P.reducedBasis F z i)
  shift_class ci _ := (ci.comp h (P.reducedBasis_class F z)).comp h (zero_class k)
  mem _ _ _ := zero_mem k _
  self _ := rfl
  comp mi mj _ ij _ := congrArg Subtype.val (show (0 : Vector k _) = P.pushMap F k z mi mj ij 0 + 0 by rw [map_zero,add_zero])

theorem coordinate_vanishing {a : M} (oa : OrdinalIn r a) (bound : κ=N.omegaOne)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    (v : M → M) (cv : h.ClassMap v)
    (mem : ∀ i, r i P.stages → r (v i) (coefficients (TwoElementRing.coefficients N) (P.reducedBasis (Presheaf.stage T a) (T.distinguished a P.stage) i)))
    (res : ∀ i, r i P.stages → ∀ j, r j P.stages → SubsetOf r i j →
      h.value (P.push (Presheaf.stage T a) (TwoElementRing.coefficients N) (T.distinguished a P.stage) i j) (v j)=v i) :
    ∀ i, r i P.stages → v i = FreeModule.zero (TwoElementRing.coefficients N) (P.reducedBasis (Presheaf.stage T a) (T.distinguished a P.stage) i) := by
  let F := Presheaf.stage T a
  let k := TwoElementRing.coefficients N
  let z := T.distinguished a P.stage
  let B := P.reducedBasis F z
  let mz := T.distinguished_mem oa P.ord
  let t := P.zeroTranslations F k z
  let V := t.affineSystem mz
  have encode {v : M → M} (c : h.ClassMap v) (valid : ∀ i, r i P.stages → r (v i) (coefficients k (B i)))
      (coh : ∀ i, r i P.stages → ∀ j, r j P.stages → SubsetOf r i j → h.value (P.push F k z i j) (v j)=v i) :
      ∃ s, V.Section h.emptySet s ∧ ∀ i, r i P.stages → h.value s i=v i := by
    obtain ⟨_,s,fs,ev,_⟩ := c.onSet h P.stages
    refine ⟨s,⟨h.IsFunction_of_values fs (fun i mi => h.mem_range.2 ⟨i,h.entry_value fs mi⟩),fun i mi => (ev i mi).symm ▸ valid i mi,?_⟩,ev⟩
    intro i mi j mj ij
    rw [ev i mi,ev j mj]
    let w : Vector k (B j) := ⟨v j,valid j mj⟩
    have add := congrArg Subtype.val (add_zero (P.pushMap F k z mi mj ij w))
    exact add.trans (coh i mi j mj ij)
  obtain ⟨s,hs,es⟩ := encode cv mem res
  obtain ⟨u,hu,eu⟩ := encode ((P.reducedBasis_class F z).comp h (zero_class k)) (fun i _ => zero_mem k _) (fun _ mi _ mj ij =>
    congrArg Subtype.val (map_zero (P.pushMap F k z mi mj ij)))
  have eq := (P.affine_unique_section oa bound inc t).unique hs hu
  exact fun i mi => (es i mi).symm.trans ((congrArg (fun X => h.value X i) eq).trans (eu i mi))
end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
