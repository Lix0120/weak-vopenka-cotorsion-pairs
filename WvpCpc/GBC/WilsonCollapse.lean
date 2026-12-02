import WvpCpc.GBC.WilsonOrdinals

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
open scoped Classical

def WellFoundedOn (X E : M) := ∀ S, SubsetOf r S X → (∃ x, r x S) →
  ∃ x, r x S ∧ ∀ y, r y S → ¬ r (h.opair y x) E

def ExtensionalOn (X E : M) := ∀ x, r x X → ∀ y, r y X →
  (∀ t, r t X → (r (h.opair t x) E ↔ r (h.opair t y) E)) → x = y

def PartialCollapse (X E D f : M) := SubsetOf r D X ∧ ∀ x, r x D →
  (∀ y, r y X → r (h.opair y x) E → r y D) ∧
  ∀ z, r z (h.value f x) ↔ ∃ y, r y X ∧ r (h.opair y x) E ∧ z = h.value f y

private def partialFormula : SetFormula 0 :=
  let v := Expr.var (A := ℕ)
  .conj (.allIn 4 (v 2) (.mem (v 4) (v 0))) (.allIn 4 (v 2) (.conj
    (.allIn 5 (v 0) (.imp (.mem (.pair (v 5) (v 4)) (v 1)) (.mem (v 5) (v 2))))
    (.all 5 (.iff (.mem (v 5) (.app (v 3) (v 4))) (.exIn 6 (v 0) (.conj
      (.mem (.pair (v 6) (v 4)) (v 1)) (.eq (v 5) (.app (v 3) (v 6)))))))))

private theorem interpret_partial (ρ : ℕ → M) : partialFormula.interpret h Fin.elim0 ρ ↔ PartialCollapse h (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  simp [partialFormula,SetFormula.interpret,SetFormula.allIn,SetFormula.exIn,SetTerm.interpret,Function.update,PartialCollapse,SubsetOf]

private def Witness (X E x y : M) := ∃ D f, PartialCollapse h X E D f ∧ r x D ∧ y = h.value f x
private def witnessClass (X E : M) := {p | ∃ x y, p = h.opair x y ∧ Witness h X E x y}

private theorem witness_mem (X E : M) : witnessClass h X E ∈ classes := by
  let w := Expr.var (A := ℕ)
  let φ : SetFormula 0 := .ex 4 (.ex 5 (.conj (partialFormula.call [w 2,w 3,w 4,w 5])
    (.conj (.mem (w 1) (w 4)) (.eq (w 0) (.app (w 5) (w 1))))))
  let σ : ℕ → Expr (Fin 4) := fun i => .var (match i with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3)
  apply h.graph_of_formula φ Fin.elim0 (fun i => Fin.elim0 i) σ ![X,E]
  intro x y
  simp [φ,w,σ,SetFormula.interpret,SetFormula.interpret_call,interpret_partial,SetTerm.interpret,Function.update,Witness]
  rfl

private theorem rel_witness (X E x y : M) : Rel r (witnessClass h X E) x y ↔ Witness h X E x y := by
  rw [h.rel_iff]
  exact ⟨fun ⟨a,b,e,H⟩ => by obtain ⟨rfl,rfl⟩ := h.opair_inj e; exact H,fun H => ⟨x,y,rfl,H⟩⟩

private theorem witness_unique {X E x y z : M} (wf : WellFoundedOn h X E) (v : Witness h X E x y) (w : Witness h X E x z) : y = z := by
  obtain ⟨D,f,p,xd,rfl⟩ := v
  obtain ⟨S,g,q,xs,rfl⟩ := w
  let w := Expr.var (A := ℕ)
  let φ : SetFormula 0 := .conj (.mem (w 0) (w 1)) (.imp (.eq (.app (w 2) (w 0)) (.app (w 3) (w 0))) .falsum)
  let σ : ℕ → Expr (Fin 4) := fun i => .var (match i with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3)
  obtain ⟨B,hB⟩ := h.separate (φ.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![S,f,g] D
  have mB (i : M) : r i B ↔ r i D ∧ r i S ∧ h.value f i ≠ h.value g i := (hB i).trans (and_congr_right fun _ => SetFormula.realize_compile h _ _ _ _)
  by_contra ne
  obtain ⟨i,hi,min⟩ := wf B (fun k hk => p.1 k ((mB k).1 hk).1) ⟨x,(mB _).2 ⟨xd,xs,ne⟩⟩
  obtain ⟨di,si,neq⟩ := (mB i).1 hi
  have same (k : M) (kX : r k X) (ki : r (h.opair k i) E) : h.value f k = h.value g k := by
    by_contra diff
    exact min k ((mB k).2 ⟨(p.2 i di).1 k kX ki,(q.2 i si).1 k kX ki,diff⟩) ki
  apply neq
  apply h.extensional
  intro t
  rw [(p.2 i di).2,(q.2 i si).2]
  exact exists_congr (fun k => and_congr_right (fun kX => and_congr_right (fun ki => by rw [same k kX ki])))

private theorem solved_domain (X E : M) : ∃ D, ∀ x, r x D ↔ ∃ y, Witness h X E x y := by
  let φ := Elementary.ex (Elementary.relation (k:=1) 0 (n:=2) 1 0)
  obtain ⟨D,hD⟩ := h.separate φ (fun _ => witnessClass h X E) (fun _ => witness_mem h _ _) Fin.elim0 X
  refine ⟨D,fun x => (hD x).trans ?_⟩
  simp only [φ,Elementary.realize_ex,Elementary.realize_relation]
  change (r x X ∧ ∃ y, Rel r (witnessClass h X E) x y) ↔ _
  simp only [rel_witness]
  exact ⟨And.right,fun H => ⟨by obtain ⟨_,S,_,q,xs,_⟩ := H; exact q.1 _ xs,H⟩⟩

private theorem pred_exists (X E x : M) : ∃ P, ∀ y, r y P ↔ r y X ∧ r (h.opair y x) E := by
  let φ := Elementary.entry (k:=0) (n:=3) 1 0 2
  obtain ⟨P,hP⟩ := h.separate φ Fin.elim0 (fun i => Fin.elim0 i) ![E,x] X
  exact ⟨P,fun _ => (hP _).trans (and_congr_right fun _ => (Elementary.realize_entry _ _ _ _ _ _).trans h.graphEntry_iff)⟩

theorem collapse_exists (X E : M) (wf : WellFoundedOn h X E) : ∃ Y f, IsFunction r X Y f ∧
    (∀ t, r t Y ↔ ∃ x, r x X ∧ t = h.value f x) ∧
    ∀ x, r x X → ∀ z, r z (h.value f x) ↔ ∃ y, r y X ∧ r (h.opair y x) E ∧ z = h.value f y := by
  obtain ⟨D,mD⟩ := solved_domain h X E
  obtain ⟨g,cg,eg⟩ := h.choiceMap (witness_mem h X E)
  have wg {x : M} (hx : r x D) : Witness h X E x (g x) := (rel_witness h _ _ _ _).1 (eg x (by simpa only [rel_witness] using (mD _).1 hx))
  have val {x D' f : M} (p : PartialCollapse h X E D' f) (hx : r x D') : r x D ∧ h.value f x = g x := by
    have w : Witness h X E x (h.value f x) := ⟨D',f,p,hx,rfl⟩
    have m := (mD x).2 ⟨_,w⟩
    exact ⟨m,witness_unique h wf w (wg m)⟩
  have good (x : M) (hx : r x D) : r x X ∧ (∀ y, r y X → r (h.opair y x) E → r y D) ∧
      ∀ t, r t (g x) ↔ ∃ y, r y X ∧ r (h.opair y x) E ∧ t = g y := by
    obtain ⟨S,f,p,xs,ev⟩ := wg hx
    refine ⟨p.1 _ xs,fun y hy e => (val p ((p.2 _ xs).1 _ hy e)).1,fun t => ?_⟩
    rw [ev,(p.2 _ xs).2]
    exact exists_congr (fun y => and_congr_right fun hy => and_congr_right fun e => by rw [(val p ((p.2 _ xs).1 _ hy e)).2])
  have allD (x : M) (hx : r x X) : r x D := by
    by_contra miss
    obtain ⟨B,mB'⟩ := h.separate (Elementary.neg (Elementary.mem (k:=0) (n:=2) 0 1)) Fin.elim0 (fun i => Fin.elim0 i) ![D] X
    have mB (i : M) : r i B ↔ r i X ∧ ¬ r i D := mB' i
    obtain ⟨a,ab,min⟩ := wf B (fun i hi => ((mB _).1 hi).1) ⟨x,(mB x).2 ⟨hx,miss⟩⟩
    obtain ⟨ax,na⟩ := (mB a).1 ab
    have prior (y : M) (hy : r y X) (ya : r (h.opair y a) E) : r y D := by
      by_contra n; exact min y ((mB _).2 ⟨hy,n⟩) ya
    obtain ⟨P,mp⟩ := pred_exists h X E a
    obtain ⟨v,_,_,_,mv⟩ := cg.onSet h P
    let g' (i : M) := if i = a then v else g i
    have cg' : h.ClassMap g' := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const a)) (h.classMap_const v) cg
    let S := h.insertSet a D
    obtain ⟨_,f,_,ef,_⟩ := cg'.onSet h S
    have ma : r a S := (h.mem_insertSet _ _ _).2 (Or.inl rfl)
    have incl {i : M} (hi : r i D) : r i S := (h.mem_insertSet _ _ _).2 (Or.inr hi)
    have old {i : M} (hi : r i D) : h.value f i = g i := (ef i (incl hi)).trans (if_neg (show i ≠ a from fun e => na (e ▸ hi)))
    have newV : h.value f a = v := (ef a ma).trans (if_pos rfl)
    have part : PartialCollapse h X E S f := by
      refine ⟨fun y hy => ((h.mem_insertSet _ _ _).1 hy).elim (fun e => e ▸ ax) (fun m => (good _ m).1),fun y hy => ?_⟩
      rcases (h.mem_insertSet _ _ _).1 hy with rfl | oldY
      · refine ⟨fun k kX ky => incl (prior k kX ky),fun t => ?_⟩
        rw [newV,mv]
        exact exists_congr (fun k => by rw [mp]; exact ⟨fun ⟨⟨kX,ka⟩,e⟩ => ⟨kX,ka,e.trans (old (prior k kX ka)).symm⟩,fun ⟨kX,ka,e⟩ => ⟨⟨kX,ka⟩,e.trans (old (prior k kX ka))⟩⟩)
      · have H := good y oldY
        refine ⟨fun k kX ky => incl (H.2.1 k kX ky),fun t => ?_⟩
        rw [old oldY,H.2.2]
        exact exists_congr (fun k => and_congr_right fun kX => and_congr_right fun ky => by rw [old (H.2.1 k kX ky)])
    exact na (val part ma).1
  obtain ⟨Y,f,hf,ef,mY⟩ := cg.onSet h X
  refine ⟨Y,f,hf,fun t => (mY t).trans (exists_congr fun x => and_congr_right fun hx => by rw [ef _ hx]),fun x hx t => ?_⟩
  rw [ef x hx,(good x (allD x hx)).2.2]
  exact exists_congr fun y => and_congr_right fun hy => by rw [ef y hy]

/-- Mostowski collapse of an internally well-founded extensional set relation. -/
theorem mostowski (X E : M) (wf : WellFoundedOn h X E) (ext : ExtensionalOn h X E) :
    ∃ Y f, TransitiveSet r Y ∧ IsFunction r X Y f ∧
      (∀ y, r y Y → ∃ x, r x X ∧ h.value f x = y) ∧
      (∀ x, r x X → ∀ y, r y X → h.value f x = h.value f y → x = y) ∧
      ∀ x, r x X → ∀ y, r y X → (r (h.opair x y) E ↔ r (h.value f x) (h.value f y)) := by
  obtain ⟨Y,f,hf,im,coll⟩ := collapse_exists h X E wf
  have inj (x : M) (hx : r x X) (y : M) (hy : r y X) (eq : h.value f x = h.value f y) : x = y := by
    by_contra ne
    let w := Expr.var (A := ℕ)
    let φ : SetFormula 0 := .exIn 3 (w 1) (.conj (.imp (.eq (w 0) (w 3)) .falsum) (.eq (.app (w 2) (w 0)) (.app (w 2) (w 3))))
    let σ : ℕ → Expr (Fin 3) := fun i => .var (match i with | 0 => 0 | 1 => 1 | _ => 2)
    obtain ⟨B,hB⟩ := h.separate (φ.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![X,f] X
    have mB (i : M) : r i B ↔ r i X ∧ ∃ j, r j X ∧ i ≠ j ∧ h.value f i = h.value f j :=
      (hB i).trans (and_congr_right fun _ => by rw [SetFormula.realize_compile h]; simp [φ,σ,w,SetFormula.interpret,SetFormula.exIn,SetTerm.interpret,Function.update]; rfl)
    obtain ⟨a,ab,min⟩ := wf B (fun i hi => ((mB _).1 hi).1) ⟨x,(mB _).2 ⟨hx,y,hy,ne,eq⟩⟩
    obtain ⟨ax,b,bx,ne,eq⟩ := (mB a).1 ab
    have one (k : M) (kx : r k X) (ka : r (h.opair k a) E) (l : M) (lx : r l X) (kl : h.value f k = h.value f l) : k = l := by
      by_contra ne
      exact min k ((mB _).2 ⟨kx,l,lx,ne,kl⟩) ka
    apply ne (ext a ax b bx ?_)
    intro t tx
    constructor
    · intro ta
      have ha := (coll a ax _).2 ⟨t,tx,ta,rfl⟩
      obtain ⟨s,sx,sb,ts⟩ := (coll b bx _).1 (eq ▸ ha)
      exact one t tx ta s sx ts ▸ sb
    · intro tb
      have hb := (coll b bx _).2 ⟨t,tx,tb,rfl⟩
      obtain ⟨s,sx,sa,ts⟩ := (coll a ax _).1 (eq.symm ▸ hb)
      exact one s sx sa t tx ts.symm ▸ sa
  refine ⟨Y,f,fun a ay z za => ?_,hf,fun y hy => ?_,inj,fun x hx y hy => ⟨fun e => (coll y hy _).2 ⟨x,hx,e,rfl⟩,fun m => ?_⟩⟩
  · obtain ⟨x,hx,rfl⟩ := (im a).1 ay
    obtain ⟨y,hy,_,rfl⟩ := (coll x hx z).1 za
    exact h.value_mem hf hy
  · obtain ⟨x,hx,rfl⟩ := (im y).1 hy
    exact ⟨x,hx,rfl⟩
  · obtain ⟨k,kx,ky,eq⟩ := (coll y hy _).1 m
    exact inj x hx k kx eq ▸ ky

end
end Cotorsion.GBC.Wilson
