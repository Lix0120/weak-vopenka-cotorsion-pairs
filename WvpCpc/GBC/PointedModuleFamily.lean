import WvpCpc.GBC.PointedModule
import WvpCpc.GBC.BilinearFamilies

namespace Cotorsion.GBC.InternalModule.PointedRightAction
open FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
variable {S : MaterialMonoidWithZero h}
noncomputable section

/-- A class of pointed actions gives a class of modules with the prescribed action on the basis. -/
theorem family (S : MaterialMonoidWithZero h) {basis zero act : M → M}
    (cb : h.ClassMap basis) (cz : h.ClassMap zero) (ca : h.ClassMap act) :
    ∃ X : M → Fields M, (∀ k, h.ClassMap (fun p => X p k)) ∧ ∀ p (P : PointedRightAction S),
      P.basis=basis p → P.zero=zero p →
      (∀ s, r s S.basis → ∀ x, r x P.basis → act (h.opair (h.opair p s) x) = P.act s x) →
      ∃ E : P.Extension N, E.fields = X p := by
  classical
  let par := h.first ∘ h.first
  have cp : h.ClassMap par := h.classMap_first.comp h h.classMap_first
  let val (z : M) := if act z = zero (par z) then FreeModule.zero N (basis (par z)) else FreeModule.basis N (basis (par z)) (act z)
  have cv : h.ClassMap val := Model.ClassMap.ite h (ca.equalizer h (cp.comp h cz))
    ((cp.comp h cb).comp h (zero_class N)) (basis_class N (cp.comp h cb) ca)
  obtain ⟨t,ct,E⟩ := Bilinear.family N (h.classMap_const S.basis) cb cb cv
  let X (p : M) : Fields M := ![coefficients N (basis p),FreeModule.zero N (basis p),FreeModule.add N (basis p),t p]
  refine ⟨X,fun k => ?_,fun p P eb ez ea => ?_⟩
  · fin_cases k
    · exact cb.comp h (carrier_class N.naturals N.fields)
    · exact cb.comp h (zero_class N)
    · exact cb.comp h (add_class N)
    · exact ct
  · have eval (s : M) (hs : r s S.basis) (x : M) (hx : r x P.basis) : val (h.opair (h.opair p s) x) = P.elem N (P.act s x) := by
      simp [val,par,Function.comp,ea s hs x hx,← eb,← ez,elem]
    have m := E p (fun i hi j hj => eval i hi j (eb ▸ hj) ▸ eb ▸ P.elem_mem N (P.closed ((S.nonzero _).1 hi).1 ((P.nonzero _).1 (eb ▸ hj)).1))
    rw [← eb] at m
    obtain ⟨B,et,ev⟩ := m
    have action (s : M) (hs : r s S.carrier) (x : M) (hx : r x P.carrier) :
        B.op (ContractedMonoidRing.vector N S s hs) (P.vector N x hx) = P.vector N (P.act s x) (P.closed hs hx) := by
      by_cases es : s=S.zero
      · subst s; simp [P.zero_act _ hx]
      by_cases ex : x=P.zero
      · subst x; simp [P.act_zero _ hs]
      let a : Point (r:=r) S.basis := ⟨s,(S.nonzero s).2 ⟨hs,es⟩⟩
      let v : Point (r:=r) P.basis := ⟨x,(P.nonzero x).2 ⟨hx,ex⟩⟩
      rw [ContractedMonoidRing.vector_basis N S a hs,P.vector_basis N v hx]
      exact Subtype.ext ((ev a v).trans (eval s a.2 x v.2))
    refine ⟨⟨B,action⟩,?_⟩
    funext k
    fin_cases k <;> simp [Extension.fields,X,eb,et]

end
end Cotorsion.GBC.InternalModule.PointedRightAction
