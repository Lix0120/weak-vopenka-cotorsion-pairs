import WvpCpc.GBC.ISPWitnesses

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open Classical in
private def countablePart (N : NaturalNumbers h) (b : M) := if CardLE h b N.set then b else h.emptySet

private theorem cCount (N : NaturalNumbers h) : h.ClassMap (countablePart N) := by
  classical
  exact Model.ClassMap.ite h (CardLE.definable h.classMap_id (h.classMap_const N.set)) h.classMap_id (h.classMap_const h.emptySet)

private theorem cnt (N : NaturalNumbers h) (b : M) : CardLE h (countablePart N b) N.set := by
  classical
  by_cases e : CardLE h b N.set
  · simp [countablePart,e]
  · simp only [countablePart,if_neg e]
    exact CardLE.of_subset fun x mx => (h.not_mem_empty x mx).elim

/-- Under ISP there is a guessing model closed under the operations for the coloring. -/
theorem model_of_isp (N : NaturalNumbers h) {μ D : M} (om : OrdinalIn r μ) (inf : r N.set μ)
    (isp : ISP N μ)
    (ub : ∀ b, SubsetOf r b D → CardLE h b N.set → ∃ e, r e D ∧ ∀ x, r x b → SubsetOf r x e) (c : M) :
    ∃ U, Small h μ U ∧ Guessing N U ∧ GuessingClosure N U D c := by
  obtain ⟨W⟩ := coloringWitnesses_exists (h:=h) D c
  obtain ⟨T,pt,tr⟩ := h.transitive_cover (h.upair (h.powerSet D) N.set)
  obtain ⟨θ,ot,mt,_,initial,reg,k,mk,cntT⟩ := ModelOps.regular_above N T μ om
  obtain ⟨A,hered⟩ := hereditarySet_exists ot initial
  have ta : SubsetOf r T A := fun x mx => (hered x).2 ⟨T,tr,mx,k,mk,cntT⟩
  have pT := tr _ pt _ (h.mem_upair.2 (Or.inl rfl))
  have nT := tr _ pt _ (h.mem_upair.2 (Or.inr rfl))
  have pow {b : M} (s : SubsetOf r b D) : r b A := ta _ (tr _ pT _ ((h.mem_powerSet _ _).2 s))
  have da := pow (b:=D) (fun _ m => m)
  have transA {x y : M} (ma : r x A) (yx : r y x) := (hered y).2 (hereditary_transitive ((hered x).1 ma) yx)
  let f : Fin 4 → M → M := ![fun p => h.interSet (h.first p) D,fun p => W.bound (h.first p),
    fun p => W.missing (h.first p),fun p => h.first (W.bad p)]
  let g : Fin 4 → M → M := ![fun p => h.second (W.bad p),fun _ => N.set,fun p => countablePart N (h.first p),rowTraces N D c]
  have cf (i : Fin 4) : h.ClassMap (f i) := by
    fin_cases i
    · exact h.classMap_interSet h.classMap_first (h.classMap_const D)
    · exact h.classMap_first.comp h W.bound_class
    · exact h.classMap_first.comp h W.missing_class
    · exact W.bad_class.comp h h.classMap_first
  let parts : Fin 8 → M → M := ![fun p => h.upair (f 0 p) (f 0 p),fun p => h.upair (f 1 p) (f 1 p),
    fun p => h.upair (f 2 p) (f 2 p),fun p => h.upair (f 3 p) (f 3 p),
    fun p => h.upair (g 0 p) (g 0 p),g 1,g 2,g 3]
  have cp (i : Fin 8) : h.ClassMap (parts i) := by
    fin_cases i
    · exact NaturalNumbers.singleton_class (cf 0)
    · exact NaturalNumbers.singleton_class (cf 1)
    · exact NaturalNumbers.singleton_class (cf 2)
    · exact NaturalNumbers.singleton_class (cf 3)
    · exact NaturalNumbers.singleton_class (W.bad_class.comp h h.classMap_second)
    · exact h.classMap_const N.set
    · exact h.classMap_first.comp h (cCount N)
    · exact rowTraces_class N D c
  let F (p : M) := h.finiteUnion (fun i => parts i p)
  have cs (p : M) : CardLE h (F p) N.set := by
    apply N.finiteUnion_countable
    intro i
    fin_cases i
    all_goals first
      | exact CardLE.singleton N (fun _ m => m) _
      | exact CardLE.of_subset (fun _ m => m)
      | exact cnt N _
      | exact rowTraces_countable N D c _
  obtain ⟨U,small,sub,du,gu,closed⟩ := isp.close_binary inf ot initial reg (ot.1 _ mt) hered da F (h.classMap_finiteUnion cp) cs
  have includePart (i : Fin 8) {x y z : M} (mx : r x U) (my : r y U) (m : r z (parts i (h.opair x y))) (za : r z A) : r z U :=
    closed x mx y my z ((h.mem_finiteUnion _ _).2 ⟨i,m⟩) za
  have cut (b : M) (mb : r b U) : r (h.interSet b D) U := by
    apply includePart 0 mb mb _ (pow (fun _ m => (h.mem_interSet.1 m).2))
    simp [parts,f]
  have natU {n : M} (mn : r n N.set) : r n U :=
    includePart 5 du du mn (ta _ (tr _ nT _ mn))
  refine ⟨U,small,gu,du,?_,cut,?_,?_,?_,?_⟩
  · intro b mb sm x mx
    apply includePart 6 mb mb _ (transA (sub b mb) mx)
    change r x (countablePart N (h.first (h.opair b b)))
    simpa [countablePart,sm] using mx
  · intro b mb bd sm
    obtain ⟨de,le⟩ := W.bound_spec b (ub b bd sm)
    exact ⟨_,includePart 1 mb mb (by simp [parts,f]) (transA da de),de,le⟩
  · intro b mb e me _ n mn
    apply includePart 7 mb me (rowTrace_mem N D c b e mn)
    apply pow
    exact fun _ m => (mem_colorRow.1 (h.mem_interSet.1 m).1).1
  · intro H mh hd co
    refine ⟨hd,?_⟩
    by_contra! no
    obtain ⟨md,bad⟩ := W.missing_spec H no
    have mu := includePart 2 mh mh (z:=W.missing H) (by simp [parts,f]) (transA da md)
    obtain ⟨y,my,le⟩ := co _ md mu
    exact bad y my le
  · intro H mh hd n mn bnd
    by_contra! no
    obtain ⟨xx,yy,xy,bad⟩ := W.bad_spec H n no
    have xu := includePart 3 mh (natU mn) (z:=h.first (W.bad (h.opair H n))) (by simp [parts,f]) (transA da (hd _ xx))
    have yu := includePart 4 mh (natU mn) (z:=h.second (W.bad (h.opair H n))) (by simp [parts,g]) (transA da (hd _ yy))
    exact bad (bnd _ xx xu _ yy yu xy)

/-- The guessing-model case of the coloring bound in Proposition B.1(ii). -/
theorem bounded_of_isp (N : NaturalNumbers h) {μ κ D : M} (om : OrdinalIn r μ) (inf : r N.set μ)
    (le : ∀ i, r i μ → CardLE h i κ) (isp : ISP N μ)
    (upper : ∀ a, SubsetOf r a D → CardLE h a κ → ∃ t, r t D ∧ ∀ x, r x a → SubsetOf r x t) :
    BoundedSubadditive N D := by
  intro c fc _ tri
  obtain ⟨U,⟨k,mk,cntU⟩,gu,closed⟩ := model_of_isp N om inf isp
    (fun b bd cnt => upper b bd (cnt.trans (le _ inf))) c
  obtain ⟨t,mt,ub⟩ := upper (h.interSet D U) (fun _ m => (h.mem_interSet.1 m).1)
    ((CardLE.of_subset (fun _ m => (h.mem_interSet.1 m).2)).trans (cntU.trans (le _ mk)))
  exact bounded_of_guessing N fc tri mt (fun x md mu => ub x (h.mem_interSet.2 ⟨md,mu⟩)) gu closed

end
end Cotorsion.GBC.Wilson.DirectedSet
