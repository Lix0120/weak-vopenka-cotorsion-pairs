import WvpCpc.GBC.CardinalSquare
import WvpCpc.GBC.AdicCardinality

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

/-- All internally finite words on a set of cardinality at most κ inject into κ. -/
theorem words_injection {κ X f : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (j : Injection h X κ f) : ∃ g, Injection h (N.words X) κ g := by
  classical
  obtain ⟨q,jq⟩ := ModelOps.square_injection h N ok inf
  let W := N.words X
  let U := h.product N.set κ
  let z := h.emptySet
  have zκ := inf z N.zero
  let get (w n : M) := if r (h.value f (h.value w n)) κ then h.value f (h.value w n) else z
  have get_mem (w n : M) : r (get w n) κ := by dsimp only [get]; split_ifs with mem <;> assumption
  have get_class {w n : M → M} (cw : h.ClassMap w) (cn : h.ClassMap n) : h.ClassMap (fun x => get (w x) (n x)) :=
    let c := (h.classMap_const f).apply h (cw.apply h cn)
    Model.ClassMap.ite h (c.membership h (h.classMap_const κ)) c (h.classMap_const z)
  let enc (x y : M) := h.value q (h.opair x y)
  have ce {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) : h.ClassMap (fun x => enc (a x) (b x)) :=
    (h.classMap_const q).apply h (ca.pair h cb)
  have em {a b : M} (aκ : r a κ) (bκ : r b κ) : r (enc a b) κ := h.value_mem jq.func (h.pair_mem_product.2 ⟨aκ,bκ⟩)
  have ei {a b c d : M} (aκ : r a κ) (bκ : r b κ) (cκ : r c κ) (dκ : r d κ) (e : enc a b=enc c d) :
      a=c ∧ b=d := h.opair_inj (jq.inj _ (h.pair_mem_product.2 ⟨aκ,bκ⟩) _ (h.pair_mem_product.2 ⟨cκ,dκ⟩) e)
  let step (p : M) := h.opair (h.successor (h.first (h.second p)))
    (enc (h.second (h.second p)) (get (h.first p) (h.first (h.second p))))
  have cstep : h.ClassMap step := (h.classMap_second.comp h (h.classMap_first.comp h h.classMap_successor)).pair h
    (ce (h.classMap_second.comp h h.classMap_second) (get_class h.classMap_first (h.classMap_second.comp h h.classMap_first)))
  let start := h.opair z z
  have zs : r start U := h.pair_mem_product.2 ⟨N.zero,zκ⟩
  obtain ⟨_,base,fb,eb,_⟩ := (h.classMap_const start).onSet h W
  have base_fn := h.IsFunction_of_values fb (fun w hw => eb w hw ▸ zs)
  obtain ⟨t,ft,ez,es⟩ := N.recursion_with_parameter base_fn cstep (fun w _ p hp => by
    obtain ⟨n,hn,x,hx,rfl⟩ := h.mem_product.1 hp
    simp only [step,h.first_pair,h.second_pair]
    exact h.pair_mem_product.2 ⟨N.succ hn,em hx (get_mem w n)⟩)
  let v (n w : M) := h.bin t n w
  let code (n w : M) := h.second (v n w)
  have s {w n : M} (hw : r w W) (hn : r n N.set) : v (h.successor n) w = h.opair (h.successor (h.first (v n w)))
      (enc (code n w) (get w (h.first (v n w)))) := by simpa only [step,h.first_pair,h.second_pair] using es n hn w hw
  have timer (w : M) (hw : r w W) : ∀ n, r n N.set → h.first (v n w)=n := by
    have cv := (((h.classMap_const t).apply h h.classMap_id).apply h (h.classMap_const w)).comp h h.classMap_first
    apply N.induction_eq cv h.classMap_id
    · exact (congrArg h.first ((ez w hw).trans (eb w hw))).trans (h.first_pair _ _)
    · intro n hn ih
      change h.first (v n w)=n at ih
      change h.first (v (h.successor n) w)=h.successor n
      rw [show h.first (v (h.successor n) w)=h.successor (h.first (v n w)) from
        (congrArg h.first (s hw hn)).trans (h.first_pair _ _),ih]
  have next {w n : M} (hw : r w W) (hn : r n N.set) : code (h.successor n) w=enc (code n w) (get w n) := by
    rw [show code (h.successor n) w=enc (code n w) (get w (h.first (v n w))) from
      (congrArg h.second (s hw hn)).trans (h.second_pair _ _),timer w hw n hn]
  have cod {w n : M} (hw : r w W) (hn : r n N.set) : r (code n w) κ := by
    have vu : r (v n w) U := h.bin_mem ft hn hw
    obtain ⟨_,_,a,ha,e⟩ := h.mem_product.1 vu
    simpa only [code,e,h.second_pair] using ha
  have agree (w u : M) (hw : r w W) (hu : r u W) : ∀ n, r n N.set →
      code n w=code n u → ∀ i, r i n → get w i=get u i := by
    let V := Expr.var (A:=ℕ)
    let φ : SetFormula 2 := (SetFormula.eq (V 1) (V 2)).imp (.allIn 3 (V 0)
      (.ex 4 (.conj (.pred 0 (.pair (V 3) (V 4))) (.pred 1 (.pair (V 3) (V 4))))))
    let a : Fin 3 → M → M := ![id,fun n => code n w,fun n => code n u]
    let K : Fin 2 → Set M := ![h.classGraph (get w),h.classGraph (get u)]
    have ck (j : Fin 2) : K j ∈ classes := by fin_cases j <;> exact get_class (h.classMap_const _) h.classMap_id
    have ca (j : Fin 3) : h.ClassMap (a j) := by
      fin_cases j
      · exact h.classMap_id
      · exact (((h.classMap_const t).apply h h.classMap_id).apply h (h.classMap_const w)).comp h h.classMap_second
      · exact (((h.classMap_const t).apply h h.classMap_id).apply h (h.classMap_const u)).comp h h.classMap_second
    have pair (b : M → M) (x y : M) : h.opair x y ∈ h.classGraph b ↔ y=b x := (h.rel_iff _).symm.trans h.rel_classGraph
    have c := h.formula_class φ (K:=K) ck a ca
    have cp : {n | code n w=code n u → ∀ i, r i n → get w i=get u i} ∈ classes := by
      simpa [φ,V,K,a,pair,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update] using c
    refine N.induction_class cp (fun _ i hi => (h.not_mem_empty i hi).elim) (fun n hn old eq i hi => ?_)
    rw [next hw hn,next hu hn] at eq
    obtain ⟨last,vv⟩ := ei (cod hw hn) (get_mem _ _) (cod hu hn) (get_mem _ _) eq
    rcases (h.mem_successor _ _).1 hi with rfl|lt
    · exact vv
    · exact old last i lt
  let len := h.domain
  let final (w : M) := enc (len w) (code (len w) w)
  have cf : h.ClassMap final := ce h.classMap_domain ((((h.classMap_const t).apply h h.classMap_domain).apply h h.classMap_id).comp h h.classMap_second)
  obtain ⟨_,g,gf,gv,_⟩ := cf.onSet h W
  refine ⟨g,h.IsFunction_of_values gf (fun w hw => gv w hw ▸ em (inf _ (N.word_domain hw).1) (cod hw (N.word_domain hw).1)),?_⟩
  intro w hw u hu eq
  obtain ⟨lw,fw⟩ := N.word_domain hw
  obtain ⟨lu,fu⟩ := N.word_domain hu
  obtain ⟨lengthEq,codeEq⟩ := ei (inf _ lw) (cod hw lw) (inf _ lu) (cod hu lu) (((gv _ hw).symm.trans eq).trans (gv _ hu))
  change h.domain w=h.domain u at lengthEq
  change code (h.domain w) w=code (h.domain u) u at codeEq
  rw [← lengthEq] at codeEq fu
  apply h.function_ext fw fu
  intro i hi
  have ev := agree w u hw hu _ lw codeEq i hi
  simp only [get,if_pos (h.value_mem j.func (h.value_mem fw hi)),if_pos (h.value_mem j.func (h.value_mem fu hi))] at ev
  exact j.inj _ (h.value_mem fw hi) _ (h.value_mem fu hi) ev

end
end Cotorsion.GBC.Wilson.NaturalNumbers
