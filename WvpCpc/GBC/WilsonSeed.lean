import WvpCpc.GBC.WilsonTermQuotient

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material FilterOn
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {X Y C D f U V : M}
noncomputable section

/-- The ultrafilter on assignments and its finite projections. -/
structure AssignmentFilter (H : PowerHom h N X Y C D f) (U : M) : Prop where
  ultra : UltraOn h (h.functions Y X) U
  cylinder : ∀ n, r n N.set → ∀ b, IsFunction r n Y b → ∀ A, SubsetOf r A (h.functions n X) →
    (r (Word.pull h X Y b A) U ↔ r A (PowerHom.fiber (h := h) (X := X) (f := f) n b))

theorem PowerHom.exists_assignmentFilter (H : PowerHom h N X Y C D f) : ∃ U, AssignmentFilter H U := by
  obtain ⟨U,u,proj⟩ := H.assignment_ultrafilter
  exact ⟨U,u,proj⟩

namespace AssignmentFilter
variable {H : PowerHom h N X Y C D f} (u : AssignmentFilter H U)
include u

theorem eval_level {n b A : M} (hn : r n N.set) (fb : IsFunction r n Y b) (sa : SubsetOf r A (h.functions n X)) :
    r b (h.value f A) ↔ Large r U (fun a => r (h.compose b a) A) := by
  have E := u.ultra.large_iff (A := Word.pull h X Y b A) (P := fun a => r (h.compose b a) A) (fun a => by
    rw [Word.mem_pull h,h.mem_functions])
  rw [E,u.cylinder n hn b fb A sa,PowerHom.mem_fiber (h := h) (X := X) (f := f)]
  exact ⟨fun m => ⟨sa,m⟩,And.right⟩

theorem eval_words {n b A : M} (hn : r n N.set) (fb : IsFunction r n Y b) (sa : SubsetOf r A (N.words X)) :
    r b (h.value f A) ↔ Large r U (fun a => r (h.compose b a) A) := by
  let B := h.interSet A (h.functions n X)
  have e := u.eval_level (A := B) hn fb (fun _ hz => (h.mem_interSet.1 hz).2)
  have ev : h.value f B = h.interSet (h.value f A) (h.functions n Y) :=
    (H.inter _ sa _ (N.level_sub_words hn)).trans (congrArg _ (H.level n hn))
  rw [ev,h.mem_interSet] at e
  refine ⟨fun m => u.ultra.large_mono (e.1 ⟨m,h.mem_functions.2 fb⟩) (fun _ _ hz => (h.mem_interSet.1 hz).1),fun l => (e.2 ?_).1⟩
  exact u.ultra.large_mono l (fun _ ha hz => h.mem_interSet.2 ⟨hz,h.mem_functions.2 (h.compose_function fb (h.mem_functions.1 ha))⟩)

end AssignmentFilter

namespace Term
def seedTerm (h : Model r classes) (X Y y : M) := h.table (fun p => h.value (h.second p) (h.first p))
  (Model.ClassMap.apply h h.classMap_second h.classMap_first) y (h.functions Y X)

theorem seedTerm_value {y a : M} (ha : r a (h.functions Y X)) :
    h.value (seedTerm h X Y y) a = h.value a y := by simp [seedTerm,h.table_val _ _ _ _ ha]

theorem seedTerm_class {I y : M → M} (cI : h.ClassMap I) (cy : h.ClassMap y) :
    h.ClassMap (fun z => h.table (fun p => h.value (h.second p) (h.first p))
        (Model.ClassMap.apply h h.classMap_second h.classMap_first) (y z) (I z)) :=
  Model.ClassMap.table_params h _ cy cI

theorem seedTerm_mem (N : NaturalNumbers h) {y : M} (hy : r y Y) (xv : SubsetOf r X V) :
    IsTerm N X Y V (seedTerm h X Y y) := by
  have zero : IsFunction r h.emptySet Y h.emptySet :=
    ⟨fun x hx => (h.not_mem_empty x hx).elim,fun x hx => (h.not_mem_empty x hx).elim⟩
  obtain ⟨b,fb,_,endpt⟩ := Word.snoc zero hy
  obtain ⟨_,ft,_⟩ := h.table_function (Model.ClassMap.apply h h.classMap_second h.classMap_first) y (h.functions Y X)
  refine ⟨h.IsFunction_of_values ft (fun _ ha => seedTerm_value ha ▸ xv _ (h.value_mem (h.mem_functions.1 ha) hy)),
    _,N.succ N.zero,b,fb,fun a ha a' ha' ag => ?_⟩
  rw [seedTerm_value ha,seedTerm_value ha']
  simpa only [endpt] using ag h.emptySet ((h.mem_successor _ _).2 (Or.inl rfl))

private theorem seed_relation_set (X Y n b t : M) : ∃ A, ∀ v, r v A ↔ IsFunction r (h.successor n) X v ∧
    ∃ a, r a (h.functions Y X) ∧ (∀ i, r i n → h.value v i = h.value a (h.value b i)) ∧ h.value v n = h.value t a := by
  let w := Expr.var (A := ℕ)
  let p : SetFormula 0 := .exIn 5 (w 1) (.conj (.allIn 6 (w 2) (.eq (.app (w 0) (w 6)) (.app (w 5) (.app (w 3) (w 6)))))
    (.eq (.app (w 0) (w 2)) (.app (w 4) (w 5))))
  let σ (i : ℕ) : Expr (Fin 5) := .var (Fin.ofNat' 5 i)
  obtain ⟨S,m⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![h.functions Y X,n,b,t] (h.functions (h.successor n) X)
  refine ⟨S,fun v => (m v).trans ?_⟩
  rw [SetFormula.realize_compile h,h.mem_functions]
  simp only [p,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,w,σ]
  rfl

private theorem seed_tuple_tests {t n b : M} (fb : IsFunction r n Y b) (st : Supported h (h.functions Y X) n b t)
    (tr : TransitiveSet r X) : ∃ A, SubsetOf r A (h.functions (h.successor n) X) ∧
    ∀ z w, IsFunction r (h.successor n) Y w → Word.Prefix h n w b → h.value w n = z →
    ∀ a, r a (h.functions Y X) →
      (r (h.compose w a) A ↔ h.value t a = h.value a z) ∧
      (r (h.compose w a) (Word.bounded h X n A) ↔ r (h.value t a) (h.value a z)) := by
  obtain ⟨A,mem⟩ := seed_relation_set (h := h) X Y n b t
  refine ⟨A,fun _ hv => h.mem_functions.2 ((mem _).1 hv).1,?_⟩
  intro z w fw pre last a ha
  have fa := h.mem_functions.1 ha
  have cmp := h.compose_function fw fa
  have endpt := (h.mem_successor n n).2 (Or.inl rfl)
  have fin : h.value (h.compose w a) n = h.value a z := (h.compose_value fw endpt).trans (congrArg _ last)
  have old (i : M) (hi : r i n) : h.value (h.compose w a) i = h.value a (h.value b i) :=
    (h.compose_value fw ((h.mem_successor _ _).2 (Or.inr hi))).trans (congrArg _ (pre i hi))
  have recover {v : M} (hv : r v A) (pv : Word.Prefix h n v (h.compose w a)) : h.value v n = h.value t a := by
    obtain ⟨_,a',ha',agreement,e⟩ := (mem v).1 hv
    exact e.trans (st _ ha' _ ha (fun i hi => (agreement i hi).symm.trans ((pv i hi).trans (old i hi))))
  refine ⟨⟨fun e => (recover e (fun _ _ => rfl)).symm.trans fin,fun e => (mem _).2 ⟨cmp,a,ha,old,fin.trans e.symm⟩⟩,?_⟩
  rw [Word.mem_bounded h]
  constructor
  · rintro ⟨_,v,hv,pv,lt⟩
    rwa [recover hv pv,fin] at lt
  · intro lt
    have zx := h.value_mem fa (last ▸ h.value_mem fw endpt)
    obtain ⟨v,fv,pv,ev⟩ := Word.snoc (h.compose_function fb fa) (tr _ zx _ lt)
    have pref : Word.Prefix h n v (h.compose w a) := fun i hi =>
      (pv i hi).trans ((h.compose_value fb hi).trans (old i hi).symm)
    exact ⟨cmp,v,(mem _).2 ⟨fv,a,ha,fun i hi => (pref i hi).trans (old i hi),ev⟩,pref,ev ▸ fin.symm ▸ lt⟩

theorem large_mem_seed {H : PowerHom h N X Y C D f} (u : AssignmentFilter H U) (tr : TransitiveSet r X)
    {t y : M} (ht : IsTerm N X Y V t) (hy : r y Y) :
    Large r U (fun a => r (h.value t a) (h.value a y)) ↔
      ∃ z, r z Y ∧ r z y ∧ Large r U (fun a => h.value t a = h.value a z) := by
  obtain ⟨n,hn,b,fb,st⟩ := ht.2
  obtain ⟨w,fw,pre,last⟩ := Word.snoc fb hy
  obtain ⟨A,sub,tests⟩ := seed_tuple_tests fb st tr
  have sn := N.succ hn
  have boundedSub : SubsetOf r (Word.bounded h X n A) (h.functions (h.successor n) X) :=
    fun _ hz => h.mem_functions.2 ((Word.mem_bounded h).1 hz).1
  have equivLarge {P Q : M → Prop} (e : ∀ a, r a (h.functions Y X) → (P a ↔ Q a)) :
      Large r U P ↔ Large r U Q :=
    ⟨fun m => u.ultra.large_mono m (fun a ha => (e a ha).1),fun m => u.ultra.large_mono m (fun a ha => (e a ha).2)⟩
  have largeBound := (u.eval_level sn fw boundedSub).trans (equivLarge (fun a ha => (tests y w fw pre last a ha).2))
  rw [← largeBound,H.bounded n hn A sub,Word.mem_bounded h]
  have projected {z v : M} (fv : IsFunction r (h.successor n) Y v) (pv : Word.Prefix h n v b) (ev : h.value v n = z) :
      r v (h.value f A) ↔ Large r U (fun a => h.value t a = h.value a z) :=
    (u.eval_level sn fv sub).trans (equivLarge (fun a ha => (tests z v fv pv ev a ha).1))
  constructor
  · rintro ⟨_,v,hv,pp,lt⟩
    have mono := H.map_mono sub (N.level_sub_words sn)
    rw [H.level _ sn] at mono
    have fv := h.mem_functions.1 (mono v hv)
    exact ⟨_,h.value_mem fv ((h.mem_successor _ _).2 (Or.inl rfl)),last ▸ lt,
      (projected fv (fun i hi => (pp i hi).trans (pre i hi)) rfl).1 hv⟩
  · rintro ⟨z,hz,zy,lz⟩
    obtain ⟨v,fv,pv,ev⟩ := Word.snoc fb hz
    exact ⟨fw,v,(projected fv pv ev).2 lz,fun i hi => (pv i hi).trans (pre i hi).symm,ev ▸ last.symm ▸ zy⟩

def seed (N : NaturalNumbers h) (X Y V U y : M) :=
  termClass h (h.functions Y X) U (termSet N X Y V) (seedTerm h X Y y)

theorem seed_mem_quotient {y : M} (hy : r y Y) (xv : SubsetOf r X V) :
    r (seed N X Y V U y) (quotient h (h.functions Y X) U (termSet N X Y V)) :=
  (mem_quotient h).2 ⟨_,(mem_termSet N).2 (seedTerm_mem N hy xv),rfl⟩

theorem mem_seed {H : PowerHom h N X Y C D f} (u : AssignmentFilter H U) (tr : TransitiveSet r X)
    (xv : SubsetOf r X V) {v y : M} (hv : r v (quotient h (h.functions Y X) U (termSet N X Y V))) (hy : r y Y) :
    r (h.opair v (seed N X Y V U y)) (quotientRelation h (h.functions Y X) U (termSet N X Y V)) ↔
      ∃ z, r z Y ∧ r z y ∧ v = seed N X Y V U z := by
  obtain ⟨t,ht,rfl⟩ := (mem_quotient h).1 hv
  have sy {z : M} (hz : r z Y) := (mem_termSet N).2 (seedTerm_mem N hz xv)
  have sm := class_mem h u.ultra.toFilterOn ht (sy hy)
  have eqn {z : M} (hz : r z Y) := class_eq h u.ultra.toFilterOn ht (sy hz)
  have eqv {P Q : M → Prop} (e : ∀ a, r a (h.functions Y X) → (P a ↔ Q a)) :
      Large r U P ↔ Large r U Q :=
    ⟨fun m => u.ultra.large_mono m (fun a ha => (e a ha).1),fun m => u.ultra.large_mono m (fun a ha => (e a ha).2)⟩
  have eq' {z : M} (hz : r z Y) : termClass h _ U _ t = seed N X Y V U z ↔ Large r U (fun a => h.value t a = h.value a z) :=
    (eqn hz).trans (eqv (fun a ha => by rw [seedTerm_value ha]))
  exact (sm.trans (eqv (fun a ha => by rw [seedTerm_value ha]))).trans
    ((large_mem_seed u tr ((mem_termSet N).1 ht) hy).trans (exists_congr (fun z =>
      and_congr_right (fun hz => and_congr_right (fun _ => (eq' (z := z) hz).symm)))))

theorem seed_class (N : NaturalNumbers h) (X Y V U : M) : h.ClassMap (seed N X Y V U) :=
  h.classMap_relationClass (h.classMap_const _) (h.classMap_const _) (seedTerm_class (h.classMap_const _) h.classMap_id)

end Term
end
end Cotorsion.GBC.Wilson
