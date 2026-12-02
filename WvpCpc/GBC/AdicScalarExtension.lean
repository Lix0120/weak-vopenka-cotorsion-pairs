import WvpCpc.GBC.AdicIntegralMap

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section
variable {I J : M}

variable {N}
theorem extend_scalars {L : FreeModule.Map (Coefficients.integer N) I J} (cL : FreeModule.Coded (Coefficients.integer N) L) :
    ∃ T : FreeModule.Map (coefficients N) I J, FreeModule.Coded (coefficients N) T ∧
      ∀ x : IntegralVector N I, T (integral N x)=integral N (L x) := by
  obtain ⟨f,F,ef⟩ := cL
  let Z := Coefficients.integer N
  let P := coefficients N
  let b := FreeModule.basisTable Z I
  have bf := FreeModule.basisTable_function Z I
  let g := h.compose (h.compose b f) (integralMap N J)
  have gf := h.compose_function (h.compose_function bf F.func) (integralMap_linear N J).func
  let t := FreeModule.lift P I (FreeModule.fields P J) g
  have tL := (FreeModule.lift_spec P (FreeModule.module P J) gf).1
  let T := FreeModule.mapOfCode P tL
  refine ⟨T,FreeModule.coded_mapOfCode P tL,?_⟩
  let v₁ (x : M) := h.value t (integralCode N x)
  let v₂ (x : M) := integralCode N (h.value f x)
  have c₁ : h.ClassMap v₁ := (h.classMap_const t).apply h (integralCode_class N)
  have c₂ : h.ClassMap v₂ := ((h.classMap_const f).apply h h.classMap_id).comp h (integralCode_class N)
  obtain ⟨S,ms⟩ := h.separation _ (c₁.equalizer h c₂) (FreeModule.coefficients Z I)
  have sm (v : IntegralVector N I) : r v.1 S ↔ T (integral N v)=integral N (L v) := by
    rw [ms,and_iff_right v.2]
    change h.value t (integralCode N v.1)=integralCode N (h.value f v.1) ↔ _
    rw [ef v]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have cls : InternalModule.Closed (h:=h) S Z.fields (FreeModule.fields Z I) := by
    refine ⟨fun x hx=>(ms x).1 hx |>.1,(sm 0).2 (by simp only [integral_zero,map_zero]),?_,?_⟩
    · intro vx hx vy hy
      let x : IntegralVector N I := ⟨vx,((ms vx).1 hx).1⟩
      let y : IntegralVector N I := ⟨vy,((ms vy).1 hy).1⟩
      exact (sm (x+y)).2 (by rw [integral_add,map_add,(sm x).1 hx,(sm y).1 hy,map_add,integral_add])
    · intro a ha vx hx
      let x : IntegralVector N I := ⟨vx,((ms vx).1 hx).1⟩
      let A : Z.Element := ⟨a,ha⟩
      have tmul (s : Pad N) (v : Vector N I) : T (scale N s v)=scale N s (T v) := T.map_smul _ _
      exact (sm (A • x)).2 (by rw [integral_smul,tmul,(sm x).1 hx,map_smul,integral_smul])
  intro x
  apply (sm x).1 (FreeModule.mem_of_basis Z cls x ?_)
  intro i _
  apply (sm _).2
  rw [integral_basis]
  apply Subtype.ext
  have val := (FreeModule.lift_spec P (FreeModule.module P J) gf).2 _ i.2
  rw [h.compose_value (h.compose_function bf F.func) i.2,h.compose_value bf i.2,FreeModule.basisTable_val Z i.2] at val
  exact val.trans ((congrArg (h.value (integralMap N J)) (ef (FreeModule.basisVector Z i))).trans (integralMap_val N _))

end
end Cotorsion.GBC.InternalPadic
