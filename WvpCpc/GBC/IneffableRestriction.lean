import WvpCpc.GBC.IneffableStructures

namespace Cotorsion.GBC.Ineffable
open Wilson InverseSystem.Material RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

def down (A v : M) := if h.first v=h.natOrdinal 0 then setTag h (h.interSet (h.second v) A)
  else listTag h (h.restrict (h.second v) A)

theorem down_class {A v : M → M} (cA : h.ClassMap A) (cv : h.ClassMap v) : h.ClassMap (fun p => down (h:=h) (A p) (v p)) :=
  Model.ClassMap.ite h ((cv.comp h h.classMap_first).equalizer h (h.classMap_const _))
    ((h.classMap_interSet (cv.comp h h.classMap_second) cA).comp h (setTag_class h))
    ((h.classMap_restrict (cv.comp h h.classMap_second) cA).comp h (listTag_class h))

theorem down_set (A s : M) : down (h:=h) A (setTag h s)=setTag h (h.interSet s A) := by
  simp only [down,setTag,h.first_pair,h.second_pair,ite_true]

theorem down_list (A l : M) : down (h:=h) A (listTag h l)=listTag h (h.restrict l A) := by
  simp only [down,listTag,h.first_pair,h.second_pair,if_neg (tag_ne h).symm]

theorem down_mem {A B v : M} (oa : OrdinalIn r A) (ab : SubsetOf r A B) (mv : r v (vertices h B)) :
    r (down (h:=h) A v) (vertices h A) := by
  rcases (mem_vertices h).1 mv with ⟨s,_,rfl⟩ | ⟨l,ml,rfl⟩
  · rw [down_set,setTag_mem h]
    exact fun _ m => (h.mem_interSet.1 m).2
  · rw [down_list,listTag_mem h]
    exact restrict_list h ab oa.1 ml

def restriction (A B : M) := h.table _ (down_class h.classMap_first h.classMap_second) A (vertices h B)

theorem restriction_class {A B : M → M} (cA : h.ClassMap A) (cB : h.ClassMap B) :
    h.ClassMap (fun p => restriction (h:=h) (A p) (B p)) :=
  Model.ClassMap.table_params h _ cA (vertices_class h cB)

theorem restriction_value {A B v : M} (mv : r v (vertices h B)) : h.value (restriction (h:=h) A B) v=down (h:=h) A v := by
  simp only [restriction,h.table_val _ _ _ _ mv,h.first_pair,h.second_pair]

theorem restriction_function {A B : M} (oa : OrdinalIn r A) (ab : SubsetOf r A B) :
    IsFunction r (vertices h B) (vertices h A) (restriction (h:=h) A B) := by
  obtain ⟨_,ff,_⟩ := h.table_function (down_class h.classMap_first h.classMap_second) A (vertices h B)
  exact h.IsFunction_of_values ff (fun v mv => restriction_value (A:=A) mv ▸ down_mem oa ab mv)

private theorem inter_subset {X A : M} (sub : SubsetOf r X A) : h.interSet X A=X :=
  h.extensional _ _ (fun x => h.mem_interSet.trans ⟨And.left,fun m => ⟨m,sub x m⟩⟩)

private theorem inter_cut {A B : M} (ab : SubsetOf r A B) (X : M) :
    h.interSet (h.interSet X B) A=h.interSet X A := by
  apply h.extensional
  intro z
  simp only [h.mem_interSet]
  exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,ab _ p.2⟩,p.2⟩⟩

private theorem diff_cut {A B : M} (ab : SubsetOf r A B) (X : M) :
    h.interSet (h.diffSet B X) A=h.diffSet A (h.interSet X A) := by
  apply h.extensional
  intro z
  simp only [h.mem_interSet,h.mem_diffSet]
  exact ⟨fun p => ⟨p.2,fun m => p.1.2 m.1⟩,fun p => ⟨⟨ab _ p.1,fun m => p.2 ⟨m,p.1⟩⟩,p.1⟩⟩

private theorem inter_dist (A X Y : M) : h.interSet (h.interSet X Y) A=h.interSet (h.interSet X A) (h.interSet Y A) := by
  apply h.extensional
  intro z
  simp only [h.mem_interSet]
  tauto

namespace Data
variable (d : Data h)

private theorem cut_marked {A B : M} (ab : SubsetOf r A B) : h.interSet (d.markedSet B) A=d.markedSet A := by
  apply h.extensional
  intro x
  simp only [h.mem_interSet,d.mem_markedSet]
  exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨ab _ p.1,p.2⟩,p.1⟩⟩

private theorem satisfies_down {A B : M} (oa : OrdinalIn r A) (ob : OrdinalIn r B) (ab : SubsetOf r A B)
    (i : Fin 9) (v w : Fin 3 → M) (ev : ∀ j : Fin 3, j.val<arities i → w j=down (h:=h) A (v j)) :
    d.satisfies B v i → d.satisfies A w i := by
  have e0 := ev 0 (by fin_cases i <;> decide)
  fin_cases i
  · intro s
    change h.first (v 0)=_ at s
    change h.first (w 0)=_
    simp only [e0,down,s,ite_true,setTag,h.first_pair]
  · intro s
    change h.first (v 0)=_ at s
    change h.first (w 0)=_
    simp only [e0,down,s,if_neg (tag_ne h).symm,listTag,h.first_pair]
  · intro s
    change v 0=setTag h h.emptySet at s
    change w 0=setTag h h.emptySet
    rw [e0,s,down_set,inter_subset (fun x m => (h.not_mem_empty x m).elim)]
  · intro s
    change v 0=setTag h (d.markedSet B) at s
    change w 0=setTag h (d.markedSet A)
    rw [e0,s,down_set,d.cut_marked ab]
  · intro s
    change v 0=listTag h (listOf h d.entry_class B) at s
    change w 0=listTag h (listOf h d.entry_class A)
    rw [e0,s,down_list,restrict_listOf h d.entry_class oa ob ab]
  · intro s
    change v 0=listTag h (emptyList h B) at s
    change w 0=listTag h (emptyList h A)
    rw [e0,s,down_list,emptyList,restrict_listOf h _ oa ob ab]
    rfl
  · rintro ⟨s,t⟩
    change h.first (v 0)=_ at s
    change v 1=setTag h (h.diffSet B (h.second (v 0))) at t
    change h.first (w 0)=_ ∧ w 1=setTag h (h.diffSet A (h.second (w 0)))
    rw [ev 1 (by decide),t,down_set,diff_cut ab,e0]
    simp only [down,s,ite_true,setTag,h.first_pair,h.second_pair,and_self]
  · rintro ⟨s,t,u⟩
    change h.first (v 0)=_ at s
    change h.first (v 1)=_ at t
    change v 2=setTag h (h.interSet (h.second (v 0)) (h.second (v 1))) at u
    change h.first (w 0)=_ ∧ h.first (w 1)=_ ∧ w 2=setTag h (h.interSet (h.second (w 0)) (h.second (w 1)))
    rw [ev 2 (by decide),u,down_set,inter_dist,e0,ev 1 (by decide)]
    simp only [down,s,t,ite_true,setTag,h.first_pair,h.second_pair,and_self]
  · rintro ⟨s,t,u⟩
    change h.first (v 0)=_ at s
    change h.first (v 1)=_ at t
    change v 2=setTag h (agreement h B (h.second (v 0)) (h.second (v 1))) at u
    change h.first (w 0)=_ ∧ h.first (w 1)=_ ∧ w 2=setTag h (agreement h A (h.second (w 0)) (h.second (w 1)))
    rw [ev 2 (by decide),u,down_set,restrict_agreement h oa ab,e0,ev 1 (by decide)]
    simp only [down,s,t,if_neg (tag_ne h).symm,ite_true,setTag,listTag,h.first_pair,h.second_pair,and_self]

theorem restriction_hom (N : NaturalNumbers h) (θ : M) {A B : M} (oa : OrdinalIn r A) (ob : OrdinalIn r B) (ab : SubsetOf r A B) :
    (language h N θ).Hom (d.stage θ B) (d.stage θ A) (restriction (h:=h) A B) := by
  have ff := restriction_function (h:=h) oa ab
  refine ⟨by simpa only [stage_carrier] using ff,?_⟩
  intro s ms t mt
  rcases (mem_symbols h).1 ms with ⟨i,rfl⟩ | ⟨ξ,mξ,rfl⟩
  · rw [d.stage_symbol N] at mt ⊢
    obtain ⟨ft,rel⟩ := d.mem_row.1 mt
    refine d.mem_row.2 ⟨h.compose_function ft ff,d.satisfies_down oa ob ab i _ _ ?_ rel⟩
    intro j mj
    have m := h.natOrdinal_mem mj
    exact (h.compose_value ft m).trans (restriction_value (h.value_mem ft m))
  · rw [d.stage_atom _ mξ] at mt ⊢
    obtain ⟨ft,rel⟩ := mem_atomRow.1 mt
    refine mem_atomRow.2 ⟨h.compose_function ft ff,?_⟩
    have m := h.natOrdinal_mem (show 0<1 by decide)
    rw [h.compose_value ft m,restriction_value (h.value_mem ft m),rel,namedAtom,down_set,inter_cut ab]
    rfl

end Data

theorem restriction_self {A v : M} (oa : OrdinalIn r A) (mv : r v (vertices h A)) : h.value (restriction (h:=h) A A) v=v := by
  rw [restriction_value mv]
  rcases (mem_vertices h).1 mv with ⟨s,ms,rfl⟩ | ⟨l,ml,rfl⟩
  · rw [down_set,inter_subset ms]
  · rw [down_list]
    apply congrArg
    apply h.function_ext ((mem_lists h).1 (restrict_list h (fun _ m => m) oa.1 ml)).1 ((mem_lists h).1 ml).1
    exact fun j mj => h.restrict_value _ mj

theorem restriction_not_injective {a b : M} (ob : OrdinalIn r b) (ab : r a b) :
    ¬Injection h (vertices h (h.successor b)) (vertices h (h.successor a)) (restriction (h:=h) (h.successor a) (h.successor b)) := by
  intro inj
  let s := h.upair b b
  have mb : r b (h.successor b) := (h.mem_successor _ _).2 (Or.inl rfl)
  have ms : r (setTag h s) (vertices h (h.successor b)) :=
    (setTag_mem h).2 (fun x m => (show x=b from or_self_iff.1 (h.mem_upair.1 m)) ▸ mb)
  have me : r (setTag h h.emptySet) (vertices h (h.successor b)) := (setTag_mem h).2 (fun x m => (h.not_mem_empty x m).elim)
  have cut : h.interSet s (h.successor a)=h.emptySet := by
    apply h.extensional
    intro x
    apply iff_of_false _ (h.not_mem_empty _)
    rintro m
    obtain ⟨q,u⟩ := h.mem_interSet.1 m
    have e : x=b := or_self_iff.1 (h.mem_upair.1 q)
    rcases (h.mem_successor _ _).1 (e ▸ u : r b (h.successor a)) with eq | ba
    · exact h.mem_irrefl b (eq ▸ ab)
    · exact h.mem_irrefl b (ob.1 a ab b ba)
  have equal : h.value (restriction (h:=h) (h.successor a) (h.successor b)) (setTag h s) =
      h.value (restriction (h:=h) (h.successor a) (h.successor b)) (setTag h h.emptySet) := by
    rw [restriction_value ms,restriction_value me,down_set,down_set,cut,inter_subset (fun x m => (h.not_mem_empty x m).elim)]
  have eq := (h.opair_inj (inj.inj _ ms _ me equal)).2
  exact h.not_mem_empty b (eq ▸ h.mem_upair.2 (Or.inl rfl))

end
end Cotorsion.GBC.Ineffable
