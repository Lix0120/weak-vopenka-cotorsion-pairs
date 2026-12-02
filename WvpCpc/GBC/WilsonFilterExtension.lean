import WvpCpc.GBC.WilsonExtender
import WvpCpc.GBC.MaximalDisjoint

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

private theorem filterFamily (I F : M) : ∃ P, ∀ U, r U P ↔ FilterOn h I U ∧ SubsetOf r F U := by
  let v := Expr.var (A := ℕ)
  let sub (s t : ℕ) : SetFormula 0 := .allIn 15 (v s) (.mem (v 15) (v t))
  let p : SetFormula 0 := AlgebraFormula.conjunction [
    .mem (v 1) (v 0),(SetFormula.mem (v 2) (v 0)).imp .falsum,
    .allIn 10 (v 0) (.allIn 11 (v 3) ((sub 10 11).imp (.mem (v 11) (v 0)))),
    .allIn 10 (v 0) (.allIn 11 (v 0) (.exIn 12 (v 0) ((sub 12 10).conj (sub 12 11)))),
    sub 4 0]
  let σ (i : ℕ) : Expr (Fin 5) := .var (Fin.ofNat' 5 i)
  obtain ⟨P,mem⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i)
    ![I,h.emptySet,h.powerSet I,F] (h.powerSet (h.powerSet I))
  refine ⟨P,fun U => (mem U).trans ?_⟩
  rw [SetFormula.realize_compile h,h.mem_powerSet]
  simp only [p,AlgebraFormula.conjunction,sub,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,
    SetTerm.interpret,Function.update,σ,v]
  change (SubsetOf r U (h.powerSet I) ∧ r I U ∧ ¬ r h.emptySet U ∧
    (∀ a, r a U → ∀ b, r b (h.powerSet I) → SubsetOf r a b → r b U) ∧
    (∀ a, r a U → ∀ b, r b U → ∃ s, r s U ∧ SubsetOf r s a ∧ SubsetOf r s b) ∧
    SubsetOf r F U ∧ (False → False)) ↔ _
  constructor
  · rintro ⟨sets,top,bot,up,meet,subF,_⟩
    refine ⟨⟨fun a ha => (h.mem_powerSet _ _).1 (sets _ ha),top,bot,
      fun a ha b ab bi => up a ha b ((h.mem_powerSet _ _).2 bi) ab,?_⟩,subF⟩
    intro a ha b hb
    obtain ⟨s,hs,sa,sb⟩ := meet _ ha _ hb
    apply up s hs (h.interSet a b)
    · exact (h.mem_powerSet _ _).2 (fun _ hz => (h.mem_powerSet _ _).1 (sets _ ha) _ (h.mem_interSet.1 hz).1)
    · exact fun z hz => h.mem_interSet.2 ⟨sa _ hz,sb _ hz⟩
  · rintro ⟨u,fU⟩
    exact ⟨fun a ha => (h.mem_powerSet _ _).2 (u.sets a ha),u.univ,u.proper,
      fun _ ha _ hb ab => u.mono _ ha _ ab ((h.mem_powerSet _ _).1 hb),
      fun _ ha _ hb => ⟨_,u.inter _ ha _ hb,fun _ hz => (h.mem_interSet.1 hz).1,fun _ hz => (h.mem_interSet.1 hz).2⟩,fU,id⟩

private theorem filterAdjoin (I U A : M) : ∃ V, ∀ B, r B V ↔ SubsetOf r B I ∧ ∃ S, r S U ∧ SubsetOf r (h.interSet S A) B := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .exIn 3 (v 1) (.allIn 4 (v 3) ((SetFormula.mem (v 4) (v 2)).imp (.mem (v 4) (v 0))))
  let σ (i : ℕ) : Expr (Fin 3) := .var (Fin.ofNat' 3 i)
  obtain ⟨V,mem⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![U,A] (h.powerSet I)
  refine ⟨V,fun B => (mem B).trans ?_⟩
  rw [SetFormula.realize_compile h,h.mem_powerSet]
  simp only [p,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,σ,v]
  apply and_congr_right
  intro _
  change (∃ S, r S U ∧ ∀ x, r x S → r x A → r x B) ↔ _
  exact ⟨fun ⟨S,s,d⟩ => ⟨S,s,fun x hx => d _ (h.mem_interSet.1 hx).1 (h.mem_interSet.1 hx).2⟩,
    fun ⟨S,s,d⟩ => ⟨S,s,fun x xs xa => d x (h.mem_interSet.2 ⟨xs,xa⟩)⟩⟩

/-- Every internal proper filter extends to an internal ultrafilter. -/
theorem FilterOn.exists_ultra {I F : M} (f : FilterOn h I F) : ∃ U, UltraOn h I U ∧ SubsetOf r F U := by
  classical
  obtain ⟨P,mem⟩ := filterFamily (h:=h) I F
  obtain ⟨U,hU,maxi⟩ := h.maximal_subset P ⟨F,(mem _).2 ⟨f,fun _ hz => hz⟩⟩ (fun C ne cp cmp => by
    obtain ⟨u,uc⟩ := ne
    let V := h.unionSet C
    have inc {v : M} (vc : r v C) : SubsetOf r v V := fun _ hz => (h.mem_unionSet _ _).2 ⟨v,vc,hz⟩
    have hf {v : M} (vc : r v C) := (mem v).1 (cp _ vc)
    refine (mem _).2 ⟨⟨?_,inc uc _ (hf uc).1.univ,?_,?_,?_⟩,fun z hz => inc uc z ((hf uc).2 z hz)⟩
    · intro z hz
      obtain ⟨v,vc,zv⟩ := (h.mem_unionSet _ _).1 hz
      exact (hf vc).1.sets _ zv
    · intro he
      obtain ⟨v,vc,ev⟩ := (h.mem_unionSet _ _).1 he
      exact (hf vc).1.proper ev
    · intro z hz y zy yi
      obtain ⟨v,vc,zv⟩ := (h.mem_unionSet _ _).1 hz
      exact inc vc _ ((hf vc).1.mono _ zv _ zy yi)
    · intro z hz y hy
      obtain ⟨v,vc,zv⟩ := (h.mem_unionSet _ _).1 hz
      obtain ⟨w,wc,yw⟩ := (h.mem_unionSet _ _).1 hy
      rcases cmp _ vc _ wc with vw | wv
      · exact inc wc _ ((hf wc).1.inter _ (vw _ zv) _ yw)
      · exact inc vc _ ((hf vc).1.inter _ zv _ (wv _ yw)))
  obtain ⟨u,fu⟩ := (mem _).1 hU
  refine ⟨U,⟨u,?_⟩,fu⟩
  intro A ai
  by_cases neg : r (h.diffSet I A) U
  · exact Or.inr neg
  obtain ⟨V,vm⟩ := filterAdjoin (h:=h) I U A
  have uv : SubsetOf r U V := fun s hs => (vm _).2 ⟨u.sets _ hs,s,hs,fun _ hz => (h.mem_interSet.1 hz).1⟩
  have pos : r A V := (vm _).2 ⟨ai,I,u.univ,fun _ hz => (h.mem_interSet.1 hz).2⟩
  have v : FilterOn h I V := by
    refine ⟨fun _ hz => ((vm _).1 hz).1,uv _ u.univ,?_,?_,?_⟩
    · intro ev
      obtain ⟨_,s,su,sa⟩ := (vm _).1 ev
      apply neg
      refine u.mono _ su _ (fun z hz => h.mem_diffSet.2 ⟨u.sets _ su _ hz,?_⟩) (fun _ hz => (h.mem_diffSet.1 hz).1)
      exact fun za => h.not_mem_empty z (sa _ (h.mem_interSet.2 ⟨hz,za⟩))
    · intro a av b ab bi
      obtain ⟨_,s,su,sa⟩ := (vm _).1 av
      exact (vm _).2 ⟨bi,s,su,fun z hz => ab z (sa z hz)⟩
    · intro a av b bv
      obtain ⟨aI,s,su,sa⟩ := (vm _).1 av
      obtain ⟨_,t,tu,tb⟩ := (vm _).1 bv
      refine (vm _).2 ⟨fun _ hz => aI _ (h.mem_interSet.1 hz).1,_,u.inter _ su _ tu,?_⟩
      intro z hz
      obtain ⟨st,zA⟩ := h.mem_interSet.1 hz
      obtain ⟨zs,zt⟩ := h.mem_interSet.1 st
      exact h.mem_interSet.2 ⟨sa _ (h.mem_interSet.2 ⟨zs,zA⟩),tb _ (h.mem_interSet.2 ⟨zt,zA⟩)⟩
  exact Or.inl (maxi _ ((mem _).2 ⟨v,fun z hz => uv z (fu z hz)⟩) uv ▸ pos)

end Cotorsion.GBC.Wilson
