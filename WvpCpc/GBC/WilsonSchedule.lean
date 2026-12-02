import WvpCpc.GBC.WilsonLos
import WvpCpc.GBC.WilsonPrefix
import WvpCpc.GBC.WilsonNaturalRecursion

namespace Cotorsion.GBC.Wilson.Term
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

theorem supported_class (I : M) {n b t : M → M} (cn : h.ClassMap n) (cb : h.ClassMap b) (ct : h.ClassMap t) :
    {s | Supported h I (n s) (b s) (t s)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let p : SetFormula 0 := .allIn 10 (v 0) (.allIn 11 (v 0) ((SetFormula.allIn 12 (v 1)
    (.eq (.app (v 10) (.app (v 2) (v 12))) (.app (v 11) (.app (v 2) (v 12))))).imp (.eq (.app (v 3) (v 10)) (.app (v 3) (v 11)))))
  let w : Fin 4 → M → M := ![fun _ => I,n,b,t]
  have c := h.formula_class p (K:=Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> first | assumption | exact h.classMap_const _)
  exact c

private theorem extend_support (N : NaturalNumbers h) {X Y V t b y : M} (hy : r y Y) (wb : r b (N.words Y)) (tt : IsTerm N X Y V t) :
    ∃ d, r d (N.words Y) ∧ Word.ProperPrefix h b d ∧ Supported h (h.functions Y X) (h.domain d) d t := by
  have ⟨m,wm,c,fc,wc⟩ := tt.2
  obtain ⟨n,wn,fb⟩ := N.mem_words.1 wb
  obtain ⟨v,fv,pre,_⟩ := Word.snoc fb hy
  obtain ⟨k,wk,nk,d,fd,vd,j,fj,dj⟩ := N.combine (N.succ wn) fv wm fc
  have eb := h.domain_of_function fb
  have ed := h.domain_of_function fd
  have in' (i : M) (hi : r i n) := (h.mem_successor _ _).2 (Or.inr hi)
  refine ⟨_,N.mem_words.2 ⟨k,wk,fd⟩,⟨?_,?_⟩,?_⟩
  · rw [eb,ed]
    exact nk n ((h.mem_successor _ _).2 (Or.inl rfl))
  · intro i hi
    rw [eb] at hi
    exact ((vd _ (in' _ hi)).trans (pre _ hi)).symm
  · intro a ha a' ha' ag
    apply wc a ha a' ha'
    intro i hi
    have at_j := ag (h.value j i) (ed ▸ h.value_mem fj hi)
    simpa [dj i hi] using at_j

variable {N : NaturalNumbers h} {X Y V F : M}
local notation "I₀" => h.functions Y X
local notation "T₀" => termSet N X Y V
local notation "K₀" => quotient h I₀ F T₀
local notation "E₀" => quotientRelation h I₀ F T₀
local notation "cl" => termClass h I₀ F T₀

/-- A descending sequence of term classes with strictly increasing supports. -/
theorem descending_schedule {S y : M} (hy : r y Y) (sub : SubsetOf r S K₀) (ne : ∃ x, r x S)
    (desc : ∀ x, r x S → ∃ z, r z S ∧ r (h.opair z x) E₀) :
    ∃ f b, ∀ i, r i N.set → r (h.value f i) T₀ ∧ r (h.value b i) (N.words Y) ∧
      Supported h I₀ (h.domain (h.value b i)) (h.value b i) (h.value f i) ∧
      Word.ProperPrefix h (h.value b i) (h.value b (h.successor i)) ∧
      r (h.opair (cl (h.value f (h.successor i))) (cl (h.value f i))) E₀ := by
  let state := {z | r (h.first z) T₀ ∧ r (cl (h.first z)) S ∧ r (h.second z) (N.words Y) ∧
      Supported h I₀ (h.domain (h.second z)) (h.second z) (h.first z)}
  have cc {t : M → M} (c : h.ClassMap t) : h.ClassMap (fun z => cl (t z)) :=
    h.classMap_relationClass (h.classMap_const _) (h.classMap_const _) c
  have c₁ := h.classMap_first.membership h (h.classMap_const T₀)
  have c₂ := (cc h.classMap_first).membership h (h.classMap_const S)
  have c₃ := h.classMap_second.membership h (h.classMap_const (N.words Y))
  have c₄ := supported_class I₀ (h.classMap_second.comp h h.classMap_domain) h.classMap_second h.classMap_first
  have cstate : state ∈ classes := h.class_conj c₁ (h.class_conj c₂ (h.class_conj c₃ c₄))
  let D := {p | Word.ProperPrefix h (h.second (h.first p)) (h.second (h.second p)) ∧
    r (h.opair (cl (h.first (h.second p))) (cl (h.first (h.first p)))) E₀}
  have cd : D ∈ classes := h.class_conj
    (Word.proper_class (h.classMap_first.comp h h.classMap_second) (h.classMap_second.comp h h.classMap_second))
    (((cc (h.classMap_second.comp h h.classMap_first)).pair h (cc (h.classMap_first.comp h h.classMap_first))).membership h (h.classMap_const E₀))
  have d (s t : M) : Rel r D s t ↔ Word.ProperPrefix h (h.second s) (h.second t) ∧
      r (h.opair (cl (h.first t)) (cl (h.first s))) E₀ := by simp [h.rel_iff,D]
  obtain ⟨x,xs⟩ := ne
  obtain ⟨t,tt,rfl⟩ := (mem_quotient h).1 (sub x xs)
  obtain ⟨n,wn,b,fb,bt⟩ := ((mem_termSet N).1 tt).2
  have initial : h.opair t b ∈ state := by
    simpa [state,h.domain_of_function fb] using (show r t T₀ ∧ r (cl t) S ∧ r b (N.words Y) ∧ Supported h I₀ n b t from ⟨tt,xs,N.mem_words.2 ⟨n,wn,fb⟩,bt⟩)
  obtain ⟨_,seq,_,_,spec⟩ := N.dependent_choice cstate cd initial (fun z hz => by
    obtain ⟨_,st,wb,_⟩ := hz
    obtain ⟨w,sw,down⟩ := desc _ st
    obtain ⟨v,vt,rfl⟩ := (mem_quotient h).1 (sub _ sw)
    obtain ⟨e,we,pr,es⟩ := extend_support N hy wb ((mem_termSet N).1 vt)
    exact ⟨h.opair v e,by simpa [state] using (show r v T₀ ∧ r (cl v) S ∧ r e (N.words Y) ∧ Supported h I₀ (h.domain e) e v from ⟨vt,sw,we,es⟩),
      (d _ _).2 (by simpa using And.intro pr down)⟩)
  let cf := (h.classMap_const seq).apply h h.classMap_id
  obtain ⟨_,f,_,ef,_⟩ := (cf.comp h h.classMap_first).onSet h N.set
  obtain ⟨_,b,_,eb,_⟩ := (cf.comp h h.classMap_second).onSet h N.set
  refine ⟨f,b,fun i hi => ?_⟩
  obtain ⟨ss,sd⟩ := spec i hi
  obtain ⟨tt,_,wb,st⟩ := ss
  obtain ⟨pr,down⟩ := (d _ _).1 sd
  rw [ef _ hi,eb _ hi,ef _ (N.succ hi),eb _ (N.succ hi)]
  exact ⟨tt,wb,st,pr,down⟩

end Cotorsion.GBC.Wilson.Term
