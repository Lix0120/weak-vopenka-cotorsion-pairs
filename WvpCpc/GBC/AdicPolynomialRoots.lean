import WvpCpc.GBC.AdicPolynomial

namespace Cotorsion.GBC.InternalPadic.Polynomial
open Wilson InverseSystem.Material InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

private theorem synthetic_division {w : M} (hw : r w (N.words (completion N))) (z : Pad N) (n : N.Element) :
    ∃ q, IsFunction r n.1 (completion N) q ∧
      (∀ i : N.Element, r i.1 n.1 → h.value q i.1=(value N hw z (i+1)).1) ∧
      ∀ (hq : r q (N.words (completion N))) (t : Pad N),
      value N hw t (n+1) + z*value N hq t n = value N hw z (n+1) + t*value N hq t n := by
  let row (i : M) := eval N w z.1 (h.successor i)
  have cr : h.ClassMap row := eval_class N (h.classMap_const _) (h.classMap_const _) h.classMap_successor
  obtain ⟨_,q,fq,vq,_⟩ := cr.onSet h n.1
  have fi : IsFunction r n.1 (completion N) q := h.IsFunction_of_values fq (fun i hi =>
    vq i hi ▸ eval_mem N hw z.2 (N.succ (N.ordinal.1 n.1 n.2 i hi)))
  have val (i : N.Element) (hi : r i.1 n.1) : h.value q i.1=(value N hw z (i+1)).1 := by
    change _=eval N w z.1 (i+1).1
    exact N.succ_val i ▸ vq _ hi
  refine ⟨q,fi,val,fun hq t => ?_⟩
  let sum {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) := ((h.classMap_const (addition N)).apply h ca).apply h cb
  let mul {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) := ((h.classMap_const (multiplication N)).apply h ca).apply h cb
  let qt := eval_class N (h.classMap_const q) (h.classMap_const t.1) h.classMap_id
  let left := sum (eval_class N (h.classMap_const w) (h.classMap_const t.1) h.classMap_successor) (mul (h.classMap_const z.1) qt)
  let right := sum (eval_class N (h.classMap_const w) (h.classMap_const z.1) h.classMap_successor) (mul (h.classMap_const t.1) qt)
  let P := {i | h.bin (addition N) (eval N w t.1 (h.successor i)) (h.bin (multiplication N) z.1 (eval N q t.1 i)) =
      h.bin (addition N) (eval N w z.1 (h.successor i)) (h.bin (multiplication N) t.1 (eval N q t.1 i))}
  have cp : P ∈ classes := left.equalizer h right
  have eqv (i : N.Element) : i.1 ∈ P ↔ value N hw t (i+1)+z*value N hq t i=value N hw z (i+1)+t*value N hq t i := by
    rw [Subtype.ext_iff]
    change _ ↔ h.bin (addition N) (eval N w t.1 (i+1).1) _= h.bin (addition N) (eval N w z.1 (i+1).1) _
    rw [N.succ_val i]; rfl
  have bot : r (0 : N.Element).1 n.1 ∨ (0 : N.Element)=n :=
    ((h.ordinal_subset h.empty_ordinal (Model.ordinal_mem N.ordinal n.2)).1 (fun i hi => (h.not_mem_empty i hi).elim)).imp_right Subtype.ext
  apply (eqv n).1 (N.bounded_induction cp bot ((eqv 0).2 (by simp [value_zero,value_one])) (fun i _ lt ih => ?_))
  have qe : coefficient N q i=value N hw z (i+1) := Subtype.ext ((at_coeff N fi i lt).trans (val i lt))
  have old := (eqv i).1 ih
  have new : (i+1).1 ∈ P := (eqv (i+1)).2 (by
    rw [value_succ N hw t (i+1),value_succ N hw z (i+1),value_succ N hq t i,qe]
    linear_combination t*old)
  exact N.succ_val i ▸ new

private theorem inject_extra {A B g n x : M} (j : Injection h B n g) (rest : ∀ y, r y A → y≠x → r y B) :
    CardLE h A (h.successor n) := by
  classical
  let c (y : M) := if y=x then n else h.value g y
  have cc : h.ClassMap c := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const x))
    (h.classMap_const _) ((h.classMap_const g).apply h h.classMap_id)
  apply CardLE.of_classMap cc
  · intro y hy
    by_cases yx : y=x
    · simp only [c,if_pos yx]; exact (h.mem_successor n n).2 (Or.inl rfl)
    · simp only [c,if_neg yx]; exact (h.mem_successor _ _).2 (Or.inr (h.value_mem j.func (rest y hy yx)))
  · intro a ha b hb eq
    by_cases ax : a=x <;> by_cases bx : b=x <;> simp only [c,ax,bx,if_true,if_false] at eq
    · exact ax.trans bx.symm
    · have bn := h.value_mem j.func (rest b hb bx)
      rw [← eq] at bn
      exact (h.mem_irrefl n bn).elim
    · have an := h.value_mem j.func (rest a ha ax)
      rw [eq] at an
      exact (h.mem_irrefl n an).elim
    · exact j.inj a (rest a ha ax) b (rest b hb bx) eq

/-- The roots of an internal nonzero polynomial of degree n inject into n. -/
theorem roots_le_degree :
    ∀ n, r n N.set → ∀ w, r w (N.words (completion N)) → h.domain w=h.successor n →
      h.value w h.emptySet ≠ (0 : Pad N).1 → CardLE h (roots N w) n := by
  classical
  let W := N.words (completion N)
  let v := Expr.var (A:=ℕ)
  let C := {p | CardLE h (roots N (h.second p)) (h.first p)}
  have cc : C ∈ classes := CardLE.definable (h.classMap_second.comp h (roots_class N)) h.classMap_first
  let φ : SetFormula 2 := .allIn 5 (v 2) ((SetFormula.pred 0 (.pair (v 5) (v 1))).imp
    (((SetFormula.eq (.app (v 5) (v 3)) (v 4)).imp .falsum).imp (.pred 1 (.pair (v 0) (v 5)))))
  let fs : Fin 5 → M → M := ![id,h.successor,fun _ => W,fun _ => h.emptySet,fun _ => (0 : Pad N).1]
  let K : Fin 2 → Set M := ![h.classGraph h.domain,C]
  have ck (i : Fin 2) : K i ∈ classes := by
    fin_cases i
    · exact h.classMap_domain
    · exact cc
  have a := h.formula_class φ (K:=K) ck fs (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_successor | exact h.classMap_const _)
  have d (g n : M) : h.opair g n ∈ h.classGraph h.domain ↔ h.domain g=n := (h.rel_iff _).symm.trans (h.rel_classGraph.trans eq_comm)
  have cP : {n | ∀ w, r w W → h.domain w=h.successor n → h.value w h.emptySet≠(0 : Pad N).1 → CardLE h (roots N w) n} ∈ classes := by
    simpa [φ,fs,K,v,C,d,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update] using a
  refine N.induction_class cP (fun w hw len lead => ?_) (fun n hn ih w hw len lead => ?_)
  · apply CardLE.of_subset
    intro x hx
    obtain ⟨xP,ev⟩ := (mem_roots N).1 hx
    have fw := (N.word_domain hw).2
    rw [len] at ev fw
    let t : Pad N := ⟨x,xP⟩
    have one : value N hw t 1=0 := Subtype.ext ev
    have c0 := at_coeff N fw (0 : N.Element) ((h.mem_successor _ _).2 (Or.inl rfl))
    exact (lead (c0.symm.trans (congrArg Subtype.val ((value_one N hw t).symm.trans one)))).elim
  · by_cases nonempty : ∃ z, r z (roots N w)
    swap
    · exact CardLE.of_subset (fun x hx => (nonempty ⟨x,hx⟩).elim)
    obtain ⟨z,hz⟩ := nonempty
    obtain ⟨zP,ez⟩ := (mem_roots N).1 hz
    let t : Pad N := ⟨z,zP⟩
    let k : N.Element := ⟨n,hn⟩
    obtain ⟨q,fq,qv,division⟩ := synthetic_division N hw t (k+1)
    have lq := (h.domain_of_function fq).trans (N.succ_val k)
    have hq : r q W := N.mem_words.2 ⟨_,(k+1).2,fq⟩
    have fw := (N.word_domain hw).2
    have ze : r (0 : N.Element).1 (k+1).1 := by
      rw [N.succ_val]
      exact (h.mem_successor _ _).2 (((h.ordinal_subset h.empty_ordinal (Model.ordinal_mem N.ordinal hn)).1 (fun i hi => (h.not_mem_empty i hi).elim)).symm)
    have wz : r (0 : N.Element).1 (h.domain w) := by
      rw [len]
      exact (h.mem_successor _ _).2 (Or.inr (N.succ_val k ▸ ze))
    have q₀ : h.value q h.emptySet≠(0 : Pad N).1 := by
      intro eq
      apply lead
      have ev := qv 0 ze
      rw [zero_add,value_one] at ev
      exact (at_coeff N fw 0 wz).symm.trans (ev.symm.trans eq)
    obtain ⟨g,j⟩ := ih q hq lq q₀
    apply inject_extra j (x:=z)
    intro x hx xz
    obtain ⟨xP,ex⟩ := (mem_roots N).1 hx
    let b : Pad N := ⟨x,xP⟩
    have dom : ((k+1)+1).1=h.domain w := by rw [N.succ_val,N.succ_val,len]
    have valz : value N hw t ((k+1)+1)=0 := Subtype.ext (by change eval N w z _=_; rw [dom]; exact ez)
    have valx : value N hw b ((k+1)+1)=0 := Subtype.ext (by change eval N w x _=_; rw [dom]; exact ex)
    have eq := division hq b
    rw [valz,valx,zero_add,zero_add] at eq
    have ne : t≠b := fun e => xz (congrArg Subtype.val e).symm
    have zero : value N hq b (k+1)=0 := by
      have prod : (t-b)*value N hq b (k+1)=0 := by linear_combination eq
      exact (mul_eq_zero.1 prod).resolve_left (sub_ne_zero.2 ne)
    exact (mem_roots N).2 ⟨xP,(h.domain_of_function fq).symm ▸ congrArg Subtype.val zero⟩

end
end Cotorsion.GBC.InternalPadic.Polynomial
