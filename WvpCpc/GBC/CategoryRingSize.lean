import WvpCpc.GBC.CategoryRingBasis
import WvpCpc.GBC.RealCodeWords
import WvpCpc.GBC.FreeCoefficients

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h) (R : RingFields M)
noncomputable section

private theorem choose_support (I : M) : ∃ w : M → M, h.ClassMap w ∧ ∀ f, r f (carrier N R I) → r (w f) (N.words I) ∧
    ∀ i, r i I → h.value f i≠R 1 → r i (h.range (w f)) := by
  let C := {p | r (h.second p) (N.words I) ∧ ∀ i, r i I → h.value (h.first p) i≠R 1 → r i (h.range (h.second p))}
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := .conj (.mem (v 0) (v 1)) (.allIn 6 (v 2) (((SetFormula.eq (.app (v 3) (v 6)) (v 4)).imp .falsum).imp (.mem (v 6) (v 5))))
  let fs : Fin 6 → M → M := ![h.second,fun _ => N.words I,fun _ => I,h.first,fun _ => R 1,h.range ∘ h.second]
  have cC : C ∈ classes := by
    have cls := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs (fun i => by fin_cases i <;> first | exact h.classMap_first | exact h.classMap_second | exact h.classMap_const _ | exact h.classMap_second.comp h h.classMap_range)
    exact cls
  obtain ⟨w,cw,pick⟩ := h.choiceMap cC
  refine ⟨w,cw,fun f hf => ?_⟩
  obtain ⟨_,g,hg,sup⟩ := (mem_carrier N R).1 hf
  have k := pick f (show ∃ g, Rel r C f g from ⟨g,(h.rel_iff _).2 (by simpa [C] using And.intro hg sup)⟩)
  simpa [C,h.rel_iff] using k

theorem realCode {I : M} (ci : N.RealCode I) (cr : N.RealCode (R 0)) : N.RealCode (carrier N R I) := by
  obtain ⟨w,cw,hs⟩ := choose_support N R I
  let g f := h.opair (w f) (h.compose (w f) f)
  have cg : h.ClassMap g := cw.pair h (h.classMap_compose cw h.classMap_id)
  apply ((ci.words N).product N (cr.words N)).pull N cg
  · intro f hf
    obtain ⟨n,hn,fw⟩ := N.mem_words.1 (hs f hf).1
    exact h.pair_mem_product.2 ⟨(hs f hf).1,N.mem_words.2 ⟨n,hn,h.compose_function fw (isFunction N R hf)⟩⟩
  · intro f hf v hv e
    obtain ⟨wEq,compEq⟩ := h.opair_inj e
    rw [← wEq] at compEq
    have same : h.range (w f)=h.range (w v) := congrArg h.range wEq
    obtain ⟨n,hn,fw⟩ := N.mem_words.1 (hs f hf).1
    apply h.function_ext (isFunction N R hf) (isFunction N R hv)
    intro i hi
    by_cases ir : r i (h.range (w f))
    · obtain ⟨k,hk,rfl⟩ := (word_range fw).1 ir
      exact (h.compose_value fw hk).symm.trans ((congrArg (fun z => h.value z k) compEq).trans (h.compose_value fw hk))
    · have fz := not_not.1 (fun ne => ir ((hs f hf).2 i hi ne))
      have vz := not_not.1 (fun ne => ir (by rw [same]; exact (hs v hv).2 i hi ne))
      exact fz.trans vz.symm

end
end Cotorsion.GBC.InternalModule.FreeModule

namespace Cotorsion.GBC.BoundedGraph.Basis
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section
open Classical

theorem basis_realCode : N.RealCode (basis h N.set) := by
  obtain ⟨f,cf,sub,inj⟩ := arrows_realCode N
  let k := h.successor h.emptySet
  let encode (p : M) := if p=one h then h.opair h.emptySet h.emptySet else h.opair k (f (h.second p))
  have ce : h.ClassMap encode := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const (one h)))
    (h.classMap_const _) ((h.classMap_const k).pair h (h.classMap_second.comp h cf))
  have cn : N.RealCode N.set := N.realCode_power_nat.sub N (fun x hx => (h.mem_powerSet _ _).2 (N.ordinal.1 _ hx))
  have empty : r h.emptySet (h.powerSet N.set) := (h.mem_powerSet _ _).2 (fun x hx => (h.not_mem_empty x hx).elim)
  have z_ne : h.emptySet ≠ k := by
    have ne : h.natOrdinal 0≠h.natOrdinal 1 := fun e => Nat.zero_ne_one (h.natOrdinal_injective e)
    exact ne
  have og (g : M) : encode (ofArrow h g)=h.opair k (f g) := by simp only [encode,ofArrow_ne_one,ite_false]; simp [ofArrow]
  have ou : encode (one h)=h.opair h.emptySet h.emptySet := by simp [encode]
  apply (cn.product N N.realCode_power_nat).pull N ce
  · intro x hx
    rcases (mem_basis h).1 hx with rfl|⟨g,hg,rfl⟩
    · rw [ou]
      exact h.pair_mem_product.2 ⟨N.zero,empty⟩
    · rw [og]
      exact h.pair_mem_product.2 ⟨N.succ N.zero,(h.mem_powerSet _ _).2 (sub _ hg)⟩
  · intro x hx y hy e
    rcases (mem_basis h).1 hx with rfl|⟨a,ha,rfl⟩ <;> rcases (mem_basis h).1 hy with rfl|⟨b,hb,rfl⟩
    · rfl
    · rw [ou,og] at e
      exact (z_ne (h.opair_inj e).1).elim
    · rw [og,ou] at e
      exact (z_ne (h.opair_inj e).1.symm).elim
    · rw [og,og] at e
      exact congrArg (ofArrow h) (inj _ ha _ hb (h.opair_inj e).2)

theorem group_le_continuum : ∃ f, Injection h (InternalModule.FreeModule.carrier N (InternalInteger.fields N) (basis h N.set)) (h.powerSet N.set) f := by
  have z : N.RealCode (InternalInteger.carrier N) := by
    apply N.realCode_power_square.sub N
    intro x hx
    obtain ⟨a,rfl⟩ := InternalInteger.represents N hx
    exact (h.mem_powerSet _ _).2 (fun t ht => (h.mem_relationClass.1 ht).1)
  exact (InternalModule.FreeModule.realCode N (InternalInteger.fields N) (basis_realCode N) z).injection N

end
end Cotorsion.GBC.BoundedGraph.Basis
