import WvpCpc.GBC.CoherentEndCoproduct
import WvpCpc.GBC.CoherentRegular

namespace Cotorsion.GBC.InternalModule.Product
open CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {X Y Z : Fields M} (P : Product (h:=h) R X Y)

theorem point_ext {v w : M} (mv : r v (P.obj 0)) (mw : r w (P.obj 0)) (ef : h.value P.fst v=h.value P.fst w)
    (es : h.value P.snd v=h.value P.snd w) : v=w :=
  (P.point _ (h.value_mem P.fst_linear.func mw) _ (h.value_mem P.snd_linear.func mw)).unique ⟨mv,ef,es⟩ ⟨mw,rfl,rfl⟩

def inl (A : RightModule h R X) (B : RightModule h R Y) := (P.lift X A _ _ (Linear.identity h X A) (zero_linear h A B)).choose
def inr (A : RightModule h R X) (B : RightModule h R Y) := (P.lift Y B _ _ (zero_linear h B A) (Linear.identity h Y B)).choose
theorem inl_linear (A : RightModule h R X) (B : RightModule h R Y) : Linear h (R 0) X P.obj (P.inl A B) :=
  (P.lift X A _ _ (Linear.identity h X A) (zero_linear h A B)).choose_spec.1.1
theorem inr_linear (A : RightModule h R X) (B : RightModule h R Y) : Linear h (R 0) Y P.obj (P.inr A B) :=
  (P.lift Y B _ _ (zero_linear h B A) (Linear.identity h Y B)).choose_spec.1.1
theorem inl_values (A : RightModule h R X) (B : RightModule h R Y) {x : M} (mx : r x (X 0)) :
    h.value P.fst (h.value (P.inl A B) x)=x ∧ h.value P.snd (h.value (P.inl A B) x)=Y 1 := by
  obtain ⟨e,f⟩ := (P.lift X A _ _ (Linear.identity h X A) (zero_linear h A B)).choose_spec.1.2 x mx
  exact ⟨e.trans (h.identity_value mx),f.trans (constantMap_value h _ mx)⟩
theorem inr_values (A : RightModule h R X) (B : RightModule h R Y) {y : M} (my : r y (Y 0)) :
    h.value P.fst (h.value (P.inr A B) y)=X 1 ∧ h.value P.snd (h.value (P.inr A B) y)=y := by
  obtain ⟨e,f⟩ := (P.lift Y B _ _ (zero_linear h B A) (Linear.identity h Y B)).choose_spec.1.2 y my
  exact ⟨e.trans (constantMap_value h _ my),f.trans (h.identity_value my)⟩

theorem decompose (A : RightModule h R X) (B : RightModule h R Y) {v : M} (mv : r v (P.obj 0)) :
    h.bin (P.obj 2) (h.value (P.inl A B) (h.value P.fst v)) (h.value (P.inr A B) (h.value P.snd v))=v := by
  have mx := h.value_mem P.fst_linear.func mv
  have my := h.value_mem P.snd_linear.func mv
  have ma := h.value_mem (P.inl_linear A B).func mx
  have mb := h.value_mem (P.inr_linear A B).func my
  apply P.point_ext (h.bin_mem P.module.add_func ma mb) mv
  · rw [P.fst_linear.map_add _ ma _ mb,(P.inl_values A B mx).1,(P.inr_values A B my).1,A.comm _ mx _ A.zero_mem,A.zero_add _ mx]
  · rw [P.snd_linear.map_add _ ma _ mb,(P.inl_values A B mx).2,(P.inr_values A B my).2,B.zero_add _ my]

def copair (f g : M) := sumMap (h:=h) (P.obj 0) (Z 2) (h.compose P.fst f) (h.compose P.snd g)
theorem copair_value {f g v : M} (mv : r v (P.obj 0)) :
    h.value (P.copair (Z:=Z) f g) v=h.bin (Z 2) (h.value f (h.value P.fst v)) (h.value g (h.value P.snd v)) :=
  (sumMap_value _ mv).trans (congrArg₂ (h.bin (Z 2)) (h.compose_value P.fst_linear.func mv) (h.compose_value P.snd_linear.func mv))
theorem copair_linear (C : RightModule h R Z) {f g : M} (F : Linear h (R 0) X Z f) (G : Linear h (R 0) Y Z g) :
    Linear h (R 0) P.obj Z (P.copair (Z:=Z) f g) :=
  sumMap_linear P.module C (Linear.compose h P.module P.fst_linear F) (Linear.compose h P.module P.snd_linear G)

end
end Cotorsion.GBC.InternalModule.Product
