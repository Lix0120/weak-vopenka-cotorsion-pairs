import WvpCpc.GBC.WilsonGraphs
import WvpCpc.GBC.QuotientSets
import WvpCpc.GBC.DependentRecursion

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
include h

private theorem ordinalPart_exists (s : M) : ∃ a, ∀ z, r z a ↔ r z s ∧ OrdinalIn r z := by
  obtain ⟨a,ha⟩ := h.separate (Elementary.ordinal (k := 0) (n := 1) 0) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0 s
  exact ⟨a,fun z => by simpa only [Elementary.realize_ordinal,Fin.cons_zero] using ha z⟩

private def ordinalPart (s : M) := (h.ordinalPart_exists s).choose
private theorem mem_ordinalPart (s z : M) : r z (h.ordinalPart s) ↔ r z s ∧ OrdinalIn r z :=
  (h.ordinalPart_exists s).choose_spec z

private theorem classMap_ordinalPart : h.ClassMap h.ordinalPart := by
  let p : Elementary 0 2 := .all ((Elementary.mem 0 1).iff ((Elementary.mem 0 2).conj (.ordinal 0)))
  apply h.classMap_of_elementary p Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
  intro s a
  simp only [p,Elementary.realize,Elementary.realize_iff,Elementary.realize_conj,Elementary.realize_ordinal]
  change (∀ z, r z a ↔ r z s ∧ OrdinalIn r z) ↔ _
  exact ⟨fun H => h.extensional _ _ (fun z => (H z).trans (h.mem_ordinalPart s z).symm),fun e => e ▸ h.mem_ordinalPart s⟩

def ordinalBound (s : M) := h.successor (h.unionSet (h.ordinalPart s))
theorem ordinalBound_ordinal (s : M) : OrdinalIn r (h.ordinalBound s) :=
  h.successor_ordinal (h.union_ordinal (fun z hz => ((h.mem_ordinalPart s z).1 hz).2))
theorem lt_ordinalBound {s i : M} (oi : OrdinalIn r i) (hi : r i s) : r i (h.ordinalBound s) := by
  have e := (h.ordinal_subset oi (h.union_ordinal (fun z hz => ((h.mem_ordinalPart s z).1 hz).2))).1
    (fun z hz => (h.mem_unionSet _ _).2 ⟨i,(h.mem_ordinalPart s i).2 ⟨hi,oi⟩,hz⟩)
  exact (h.mem_successor _ _).2 e.symm
theorem classMap_ordinalBound : h.ClassMap h.ordinalBound :=
  (h.classMap_ordinalPart.comp h h.classMap_unionSet).comp h h.classMap_successor

/-- A strictly increasing ordinal class with every value above the specified bound on its predecessors. -/
private theorem ordinal_growth {f : M → M} (hf : h.ClassMap f)
    (fo : ∀ a, OrdinalIn r a → OrdinalIn r (f a)) :
    ∃ g : M → M, h.ClassMap g ∧ (∀ a, OrdinalIn r a → OrdinalIn r (g a)) ∧
      ∀ a, OrdinalIn r a → ∃ t, OrdinalIn r t ∧ g a = f t ∧ ∀ i, r i a → r (g i) t := by
  let step := f ∘ h.ordinalBound ∘ h.range
  have sc : h.ClassMap step := (h.classMap_range.comp h h.classMap_ordinalBound).comp h hf
  obtain ⟨G,hG,index,rec⟩ := sc.recursion h
  let g := h.classValue G
  have val (a : M) (oa : OrdinalIn r a) : Rel r G a (g a) := h.classValue_rel (rec a oa).1.exists
  have cls : h.ClassMap g := h.classMap_classValue hG (fun a x y hx hy => by
    obtain ⟨p,hp,e⟩ := hx
    obtain ⟨b,z,ob,eq⟩ := index p hp
    have ab := (h.opair_inj ((h.ordered_iff.1 e).symm.trans (h.ordered_iff.1 eq))).1
    exact (rec a (ab ▸ ob)).1.unique ⟨p,hp,e⟩ hy)
  have ord (a : M) (oa : OrdinalIn r a) : OrdinalIn r (g a) := by
    obtain ⟨_,s,_,ev⟩ := rec a oa
    exact ((ev _).1 (val a oa)) ▸ fo _ (h.ordinalBound_ordinal (h.range s))
  refine ⟨g,cls,ord,fun a oa => ?_⟩
  obtain ⟨_,s,hs,ev⟩ := rec a oa
  refine ⟨_,h.ordinalBound_ordinal (h.range s),(ev _).1 (val a oa),fun i hi => ?_⟩
  have oi := ordinal_mem oa hi
  exact h.lt_ordinalBound (ord i oi) (h.mem_range.2 ⟨i,(h.initial_entry hs i (g i)).2 ⟨val i oi,hi⟩⟩)

theorem ordinalClass_mem : {a | OrdinalIn r a} ∈ classes := by
  have H := h.comprehension (Elementary.ordinal (k := 0) (n := 1) 0) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
  exact (show (Elementary.ordinal (k := 0) (n := 1) 0).classOf r Fin.elim0 Fin.elim0 = {a | OrdinalIn r a} by ext; simp [Elementary.classOf]) ▸ H

private theorem inductive_ordinals : ∃ I, r h.emptySet I ∧ (∀ a, r a I → OrdinalIn r a) ∧ ∀ a, r a I → r (h.successor a) I := by
  obtain ⟨w,e,ee,ew,hs⟩ := h.infinity
  have eq := h.extensional e h.emptySet (fun z => iff_of_false (ee z) (h.not_mem_empty z))
  refine ⟨h.ordinalPart w,(h.mem_ordinalPart _ _).2 ⟨eq ▸ ew,h.empty_ordinal⟩,
    fun a ha => ((h.mem_ordinalPart w a).1 ha).2,fun a ha => ?_⟩
  obtain ⟨aw,oa⟩ := (h.mem_ordinalPart _ _).1 ha
  obtain ⟨b,bw,eb⟩ := hs a aw
  have es := h.extensional b (h.successor a) (fun z => (eb z).trans (h.mem_successor a z).symm)
  exact (h.mem_ordinalPart _ _).2 ⟨es ▸ bw,h.successor_ordinal oa⟩

private def bounds (f : M → M) (γ : M) : Set M :=
  {p | ∃ a b, p = h.opair a b ∧ OrdinalIn r b ∧ r γ b ∧ r a b ∧ ∀ i, r i a → r (f i) b}

private theorem rel_bounds (f : M → M) (γ a b : M) : Rel r (h.bounds f γ) a b ↔
    OrdinalIn r b ∧ r γ b ∧ r a b ∧ ∀ i, r i a → r (f i) b := by
  rw [h.rel_iff]; exact ⟨fun ⟨x,y,e,H⟩ => by obtain ⟨rfl,rfl⟩ := h.opair_inj e; exact H,fun H => ⟨a,b,rfl,H⟩⟩

private theorem bounds_mem {f : M → M} (hf : h.ClassMap f) (γ : M) : h.bounds f γ ∈ classes := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 2 := .conj (.pred 0 (v 0)) (.conj (.mem (v 2) (v 0)) (.conj (.mem (v 1) (v 0))
    (.allIn 3 (v 1) (.ex 4 (.conj (.pred 1 (.pair (v 3) (v 4))) (.mem (v 4) (v 0)))))))
  let σ : ℕ → Expr (Fin 3) := fun i => .var (match i with | 0 => 0 | 1 => 1 | _ => 2)
  apply h.graph_of_formula p ![{a | OrdinalIn r a},h.classGraph f] (fun i => by fin_cases i <;> first | exact h.ordinalClass_mem | exact hf) σ ![γ]
  intro a b
  have rel (x y : M) : h.opair x y ∈ h.classGraph f ↔ y = f x := (h.rel_iff _).symm.trans h.rel_classGraph
  simp [p,v,σ,SetFormula.interpret,SetFormula.allIn,SetTerm.interpret,Function.update,rel]
  intros; rfl

/-- Closure points of an ordinal class function are unbounded in every GBC model. -/
theorem exists_ordinal_closed_above {f : M → M} (hf : h.ClassMap f) (fo : ∀ a, OrdinalIn r a → OrdinalIn r (f a))
    (γ : M) (oγ : OrdinalIn r γ) : ∃ δ, OrdinalIn r δ ∧ r γ δ ∧ ∀ i, r i δ → r (f i) δ := by
  obtain ⟨b,bc,bpick⟩ := h.choiceMap (h.bounds_mem hf γ)
  have bound (a : M) (oa : OrdinalIn r a) : OrdinalIn r (b a) ∧ r γ (b a) ∧ r a (b a) ∧ ∀ i, r i a → r (f i) (b a) := by
    apply (h.rel_bounds f γ a _).1
    apply bpick
    obtain ⟨s,_,_,_,image⟩ := hf.onSet h a
    let t := h.unionPair (h.upair a γ) s
    exact ⟨h.ordinalBound t,(h.rel_bounds _ _ _ _).2 ⟨h.ordinalBound_ordinal _,h.lt_ordinalBound oγ (h.mem_unionPair.2 (Or.inl (h.mem_upair.2 (Or.inr rfl)))),
      h.lt_ordinalBound oa (h.mem_unionPair.2 (Or.inl (h.mem_upair.2 (Or.inl rfl)))),
      fun i hi => h.lt_ordinalBound (fo _ (ordinal_mem oa hi)) (h.mem_unionPair.2 (Or.inr ((image _).2 ⟨i,hi,rfl⟩)))⟩⟩
  obtain ⟨g,gc,go,step⟩ := h.ordinal_growth bc (fun a oa => (bound a oa).1)
  obtain ⟨I,zero,ord,succ⟩ := h.inductive_ordinals
  obtain ⟨S,_,_,_,im⟩ := gc.onSet h I
  have image (i : M) (hi : r i I) : r (g i) S := (im _).2 ⟨i,hi,rfl⟩
  obtain ⟨t,ot,gt,_⟩ := step h.emptySet h.empty_ordinal
  refine ⟨h.unionSet S,h.union_ordinal (fun z hz => by obtain ⟨i,hi,rfl⟩ := (im z).1 hz; exact go _ (ord i hi)),
    (h.mem_unionSet _ _).2 ⟨_,image _ zero,gt ▸ (bound _ ot).2.1⟩,?_⟩
  intro z hz
  obtain ⟨a,ha,za⟩ := (h.mem_unionSet _ _).1 hz
  obtain ⟨i,hi,rfl⟩ := (im _).1 ha
  obtain ⟨t,ot,gt,before⟩ := step (h.successor i) (h.successor_ordinal (ord i hi))
  have it := before i ((h.mem_successor _ _).2 (Or.inl rfl))
  exact (h.mem_unionSet _ _).2 ⟨_,image _ (succ i hi),gt ▸ (bound _ ot).2.2.2 z (ot.1 _ it _ za)⟩

/-- A class function giving a closure point strictly above each ordinal. -/
theorem closurePoint_map {f : M → M} (hf : h.ClassMap f) (fo : ∀ a, OrdinalIn r a → OrdinalIn r (f a)) :
    ∃ b : M → M, h.ClassMap b ∧ ∀ a, OrdinalIn r a →
      OrdinalIn r (b a) ∧ r a (b a) ∧ ∀ i, r i (b a) → r (f i) (b a) := by
  let good : Set M := {p | ∃ a b, p = h.opair a b ∧ OrdinalIn r b ∧ r a b ∧ ∀ i, r i b → r (f i) b}
  have rel (a b : M) : Rel r good a b ↔ OrdinalIn r b ∧ r a b ∧ ∀ i, r i b → r (f i) b := by
    rw [h.rel_iff]
    exact ⟨fun ⟨x,y,e,H⟩ => by obtain ⟨rfl,rfl⟩ := h.opair_inj e; exact H,fun H => ⟨a,b,rfl,H⟩⟩
  have goodC : good ∈ classes := by
    let v := Expr.var (A := ℕ)
    let p : SetFormula 2 := .conj (.pred 0 (v 0)) (.conj (.mem (v 1) (v 0))
      (.allIn 2 (v 0) (.ex 3 (.conj (.pred 1 (.pair (v 2) (v 3))) (.mem (v 3) (v 0))))))
    let σ : ℕ → Expr (Fin 2) := fun i => .var (if i = 0 then 0 else 1)
    apply h.graph_of_formula p ![{a | OrdinalIn r a},h.classGraph f]
      (fun i => by fin_cases i <;> first | exact h.ordinalClass_mem | exact hf) σ Fin.elim0
    intro a b
    have pair (x y : M) : h.opair x y ∈ h.classGraph f ↔ y = f x := (h.rel_iff _).symm.trans h.rel_classGraph
    simp [p,v,σ,SetFormula.interpret,SetFormula.allIn,SetTerm.interpret,Function.update,pair]
  obtain ⟨b,bc,pick⟩ := h.choiceMap goodC
  have val (a : M) (oa : OrdinalIn r a) : OrdinalIn r (b a) ∧ r a (b a) ∧ ∀ i, r i (b a) → r (f i) (b a) := by
    apply (rel a _).1 (pick a ?_)
    obtain ⟨δ,H⟩ := h.exists_ordinal_closed_above hf fo a oa
    exact ⟨δ,(rel a δ).2 H⟩
  exact ⟨b,bc,val⟩

/-- The reindexing of Wilson's diagram by a strictly increasing class of closure points. -/
theorem closure_stages {f : M → M} (hf : h.ClassMap f) (fo : ∀ a, OrdinalIn r a → OrdinalIn r (f a)) :
    ∃ s : M → M, h.ClassMap s ∧ (∀ a, OrdinalIn r a → OrdinalIn r (s a)) ∧
      (∀ a, OrdinalIn r a → ∀ i, r i a → r (s i) (s a)) ∧ ∀ a, OrdinalIn r a → ∀ i, r i (s a) → r (f i) (s a) := by
  obtain ⟨b,bc,val⟩ := h.closurePoint_map hf fo
  obtain ⟨s,sc,so,step⟩ := h.ordinal_growth bc (fun a oa => (val a oa).1)
  refine ⟨s,sc,so,fun a oa i hi => ?_,fun a oa => ?_⟩
  · obtain ⟨t,ot,e,old⟩ := step a oa
    exact e ▸ (val t ot).1.1 _ (val t ot).2.1 _ (old i hi)
  · obtain ⟨t,ot,e,_⟩ := step a oa
    exact e ▸ (val t ot).2.2

/-- WVP gives a nontrivial internal homomorphism on stages closed under any specified ordinal class function. -/
theorem nontrivial_at_closure_points (hw : ModelWVP r classes) {f : M → M} (hf : h.ClassMap f)
    (fo : ∀ a, OrdinalIn r a → OrdinalIn r (f a)) {g : M → M} (hg : h.ClassMap g)
    (graph : ∀ a, OrdinalIn r a → IsGraph r (g a)) (π : M → M → M)
    (hom : ∀ a b, OrdinalIn r a → OrdinalIn r b → r a b ∨ a = b → IsGraphHom r (g b) (g a) (π a b)) :
    ∃ a b q, OrdinalIn r a ∧ OrdinalIn r b ∧ (∀ i, r i a → r (f i) a) ∧ (∀ i, r i b → r (f i) b) ∧
      IsGraphHom r (g b) (g a) q ∧ ∀ _ : r a b ∨ a = b, q ≠ π a b := by
  obtain ⟨s,sc,so,mono,closed⟩ := h.closure_stages hf fo
  have le (a b : M) (ob : OrdinalIn r b) (e : r a b ∨ a = b) : r (s a) (s b) ∨ s a = s b :=
    e.elim (fun m => Or.inl (mono b ob a m)) (fun m => Or.inr (congrArg s m))
  obtain ⟨a,b,q,oa,ob,arr,ne⟩ := h.exists_nontrivial_of_modelWVP hw (g ∘ s) (sc.comp h hg)
    (fun a o => graph _ (so a o)) (fun i j => π (s i) (s j)) (fun i j oi oj ej => hom _ _ (so i oi) (so j oj) (le i j oj ej))
  refine ⟨s a,s b,q,so a oa,so b ob,closed a oa,closed b ob,arr,fun e => ne ?_⟩
  rcases h.ordinal_trichotomy oa ob with ab | ab | ba
  · exact Or.inl ab
  · exact Or.inr ab
  · have m := mono _ oa _ ba
    rcases e with e | e
    · exact (h.mem_irrefl _ ((so a oa).1 _ m _ e)).elim
    · exact (h.mem_irrefl _ (e ▸ m)).elim

end
end Cotorsion.GBC.Model
