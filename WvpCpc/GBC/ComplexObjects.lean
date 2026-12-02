import WvpCpc.GBC.CoherentEndPointMaps
import WvpCpc.GBC.RelationTuples

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- A three-term complex of material right modules. -/
structure Complex (h : Model r classes) (R : RingFields M) where
  X₁ : Fields M
  X₂ : Fields M
  X₃ : Fields M
  m₁ : RightModule h R X₁
  m₂ : RightModule h R X₂
  m₃ : RightModule h R X₃
  f : M
  g : M
  lf : Linear h (R 0) X₁ X₂ f
  lg : Linear h (R 0) X₂ X₃ g
  zero : ∀ x, r x (X₁ 0) → h.value g (h.value f x)=X₃ 1

namespace Complex
variable {R : RingFields M}
def term (K : Complex h R) : Fin 3 → Fields M := ![K.X₁,K.X₂,K.X₃]
theorem term_module (K : Complex h R) (i : Fin 3) : RightModule h R (K.term i) := by
  fin_cases i
  · exact K.m₁
  · exact K.m₂
  · exact K.m₃

structure Hom (K L : Complex h R) where
  map : Fin 3 → M
  linear : ∀ i, Linear h (R 0) (K.term i) (L.term i) (map i)
  comm₁₂ : ∀ x, r x (K.X₁ 0) → h.value L.f (h.value (map 0) x)=h.value (map 1) (h.value K.f x)
  comm₂₃ : ∀ x, r x (K.X₂ 0) → h.value L.g (h.value (map 1) x)=h.value (map 2) (h.value K.g x)

namespace Hom
variable {K L N : Complex h R}
@[ext] theorem ext {F G : Hom K L} (hf : ∀ i, F.map i=G.map i) : F=G := by
  cases F; cases G
  congr
  funext i
  exact hf i

def identity (K : Complex h R) : Hom K K where
  map i := h.identity (K.term i 0)
  linear i := Linear.identity h _ (K.term_module i)
  comm₁₂ _ mx := (congrArg (h.value K.f) (h.identity_value mx)).trans (h.identity_value (h.value_mem K.lf.func mx)).symm
  comm₂₃ _ mx := (congrArg (h.value K.g) (h.identity_value mx)).trans (h.identity_value (h.value_mem K.lg.func mx)).symm

def comp (F : Hom K L) (G : Hom L N) : Hom K N where
  map i := h.compose (F.map i) (G.map i)
  linear i := Linear.compose h (K.term_module i) (F.linear i) (G.linear i)
  comm₁₂ x mx := by
    rw [h.compose_value (F.linear 0).func mx,G.comm₁₂ _ (h.value_mem (F.linear 0).func mx),F.comm₁₂ _ mx,h.compose_value (F.linear 1).func (h.value_mem K.lf.func mx)]
  comm₂₃ x mx := by
    rw [h.compose_value (F.linear 1).func mx,G.comm₂₃ _ (h.value_mem (F.linear 1).func mx),F.comm₂₃ _ mx,h.compose_value (F.linear 2).func (h.value_mem K.lg.func mx)]

end Hom
end Complex
end
end Cotorsion.GBC.InternalModule
