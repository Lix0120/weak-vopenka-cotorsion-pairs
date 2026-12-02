import WvpCpc.GBC.WilsonRepresentatives

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

structure Jonsson (h : Model r classes) (ω X F : M) : Prop where
  func : IsFunction r (h.functions ω X) X F
  realizes : ∀ g, Injection h X X g → ∀ z, r z X → ∃ s, IsFunction r ω X s ∧ h.value F (h.compose s g) = z

namespace ModelOps
variable (h)
noncomputable section
private def tagTest : Set M := {p | (∃ u, r u (h.first (h.first p)) ∧ h.second p = h.opair h.emptySet u) ∨ h.second p = h.opair (h.successor h.emptySet) (h.second (h.first p))}

private theorem tagTest_class : tagTest h ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let p : SetFormula 0 := .disj (.exIn 5 (v 1) (.eq (v 0) (.pair (v 3) (v 5)))) (.eq (v 0) (.pair (v 4) (v 2)))
  let w : Fin 5 → M → M := ![h.second,h.first ∘ h.first,h.second ∘ h.first,fun _ => h.emptySet,fun _ => (h.successor h.emptySet)]
  have cls := h.formula_class p (K:=Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> first | exact h.classMap_second | exact h.classMap_first.comp h h.classMap_first | exact h.classMap_first.comp h h.classMap_second | exact h.classMap_const _)
  exact cls

private def tagged (X p : M) := h.classSection (tagTest_class h) p X
private theorem mem_tagged {X p a : M} : r a (tagged h X p) ↔ r a X ∧
    ((∃ u, r u (h.first p) ∧ a = h.opair h.emptySet u) ∨ a = h.opair (h.successor h.emptySet) (h.second p)) := by
  simp [tagged,h.mem_classSection,tagTest]
private theorem tagged_class (X : M) : h.ClassMap (tagged h X) := h.classMap_classSection _ h.classMap_id (h.classMap_const _)

theorem injection_class {A B f : M → M} (ca : h.ClassMap A) (cb : h.ClassMap B) (cf : h.ClassMap f) :
    {p | Injection h (A p) (B p) (f p)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let p : SetFormula 0 := .conj (AlgebraFormula.function.call [v 0,v 1,v 2]) (.allIn 3 (v 0) (.allIn 4 (v 0)
    ((SetFormula.eq (.app (v 2) (v 3)) (.app (v 2) (v 4))).imp (.eq (v 3) (v 4)))))
  let w : Fin 3 → M → M := ![A,B,f]
  have cls := h.formula_class p (K:=Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> assumption)
  convert cls using 1
  ext z
  simp only [Set.mem_setOf_eq,p,v,SetFormula.interpret,SetFormula.interpret_call,SetFormula.allIn,SetTerm.interpret,Function.update,GraphFormula.interpret_function]
  exact ⟨fun i => ⟨i.func,i.inj⟩,fun ⟨fs,inj⟩ => ⟨fs,inj⟩⟩

/-- The ω-Jónsson operation from the diagonal enumeration of injections. -/
theorem jonsson_of_injection {ω X code : M} (c : Injection h (h.powerSet X) (h.functions ω X) code)
    (zero : r h.emptySet X) (one : r (h.successor h.emptySet) X) (pair : ∀ x, r x X → ∀ y, r y X → r (h.opair x y) X) :
    ∃ F, Jonsson h ω X F := by
  classical
  obtain ⟨J,mJ⟩ := h.separation _ (injection_class h (h.classMap_const X) (h.classMap_const X) h.classMap_id) (h.functions X X)
  have inj (g : M) : r g J ↔ Injection h X X g := (mJ g).trans ⟨And.right,fun hi => ⟨h.mem_functions.2 hi.func,hi⟩⟩
  let D := h.product J X
  let A := h.functions ω X
  have dm (p : M) (pd : r p D) : r (h.first p) J ∧ r (h.second p) X ∧ p = h.opair (h.first p) (h.second p) := by
    obtain ⟨g,hg,x,hx,rfl⟩ := h.mem_product.1 pd
    simp [hg,hx]
  have seqc := (tagged_class h X).comp h ((h.classMap_const code).apply h h.classMap_id)
  obtain ⟨_,k,fk,ek,_⟩ := seqc.onSet h D
  have tagpow (p : M) : r (tagged h X p) (h.powerSet X) := (h.mem_powerSet _ _).2 (fun _ hz => ((mem_tagged h).1 hz).1)
  have ne : (h.successor h.emptySet) ≠ h.emptySet := h.successor_ne_empty _
  have subg {p : M} (pd : r p D) : SubsetOf r (h.first p) X := by
    intro t ht
    obtain ⟨x,y,hx,hy,ht'⟩ := ((inj _).1 (dm _ pd).1).func.1 t ht
    exact h.ordered_iff.1 ht' ▸ pair x hx y hy
  have ki : Injection h D A k := by
    refine ⟨h.IsFunction_of_values fk (fun p hp => ek p hp ▸ h.value_mem c.func (tagpow p)),?_⟩
    intro p hp s hs eqn
    have tags := c.inj _ (tagpow p) _ (tagpow s) (((ek _ hp).symm.trans eqn).trans (ek _ hs))
    have tag (z : M) := Iff.trans ((mem_tagged h (p:=p) (a:=z)).symm) (tags ▸ (mem_tagged h (p:=s) (a:=z)))
    have second' := (tag (h.opair (h.successor h.emptySet) (h.second p))).1 ⟨pair _ one _ (dm _ hp).2.1,Or.inr rfl⟩
    have es : h.second p = h.second s := by
      rcases second'.2 with ⟨u,_,eu⟩ | eu
      · exact (ne (h.opair_inj eu).1).elim
      · exact (h.opair_inj eu).2
    have field {v w : M} (vD : r v D) (t : tagged h X v = tagged h X w) : SubsetOf r (h.first v) (h.first w) := by
      intro z hz
      have m := (mem_tagged h (p:=v) (a:=h.opair h.emptySet z)).2 ⟨pair _ zero _ (subg vD z hz),Or.inl ⟨z,hz,rfl⟩⟩
      rcases ((mem_tagged h).1 (t ▸ m)).2 with ⟨x,hx,ex⟩ | ex
      · exact (h.opair_inj ex).2 ▸ hx
      · exact (ne (h.opair_inj ex).1.symm).elim
    have ef := h.extensional _ _ (fun z => ⟨field hp tags z,field hs tags.symm z⟩)
    exact (dm _ hp).2.2.trans ((congrArg₂ h.opair ef es).trans (dm _ hs).2.2.symm)
  have idin : Injection h X X (h.identity X) := ⟨h.identity_function _,fun a ha b hb eqn => (h.identity_value ha).symm.trans (eqn.trans (h.identity_value hb))⟩
  have nD : ∃ p, r p D := ⟨_,h.pair_mem_product.2 ⟨(inj _).2 idin,zero⟩⟩
  let e (z : M) := h.compose (h.second z) (h.first (h.first z))
  have ce : h.ClassMap e := h.classMap_compose h.classMap_second (h.classMap_first.comp h h.classMap_first)
  obtain ⟨t,it,pick⟩ := representatives h ki nD ce (fun p hp a ha => by
    simpa [e] using h.mem_functions.2 (h.compose_function (h.mem_functions.1 ha) ((inj _).1 (dm p hp).1).func)) (fun p hp a ha b hb eqn => by
    have hj := (inj _).1 (dm p hp).1
    have af := h.mem_functions.1 ha
    have bf := h.mem_functions.1 hb
    apply h.function_ext af bf
    intro i hi
    apply hj.inj _ (h.value_mem af hi) _ (h.value_mem bf hi)
    simpa [e,h.compose_value af hi,h.compose_value bf hi] using congrArg (fun z => h.value z i) eqn)
  obtain ⟨p,cp,pD,retr⟩ := left_inverse h ((h.classMap_const t).apply h h.classMap_id) nD it.inj
  obtain ⟨_,F,fF,eF,_⟩ := (cp.comp h h.classMap_second).onSet h A
  refine ⟨F,⟨h.IsFunction_of_values fF (fun a ha => eF _ ha ▸ (dm _ (pD a)).2.1),?_⟩⟩
  intro g ig z hz
  let d := h.opair g z
  have hd : r d D := h.pair_mem_product.2 ⟨(inj _).2 ig,hz⟩
  obtain ⟨a,ha,ea⟩ := pick d hd
  have eqn : h.value t d = h.compose a g := by simpa [e,d] using ea
  exact ⟨a,h.mem_functions.1 ha,by rw [← eqn,eF _ (h.value_mem it.func hd)]; change h.second (p (h.value t d)) = z; exact (congrArg h.second (retr d hd)).trans (h.second_pair _ _)⟩

end
end ModelOps
end Cotorsion.GBC.Wilson
