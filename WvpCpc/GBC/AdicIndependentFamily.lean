import WvpCpc.GBC.AdicAdjoin

namespace Cotorsion.GBC.InternalPadic
open Wilson InverseSystem.Material InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

/-- No nonzero quadratic with coefficients in S vanishes at x. -/
def AvoidsQuadratics (S x : M) : Prop :=
  ∀ a, r a S → ∀ b, r b S → ∀ c, r c S → quadraticValue N a b c x=(0 : Pad N).1 →
    a=(0 : Pad N).1 ∧ b=(0 : Pad N).1 ∧ c=(0 : Pad N).1

theorem avoidsQuadratics_class {S x : M → M} (cs : h.ClassMap S) (cx : h.ClassMap x) :
    {p | AvoidsQuadratics N (S p) (x p)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let mul (a b : Expr ℕ) := Expr.app (.app (v 3) a) b
  let add (a b : Expr ℕ) := Expr.app (.app (v 4) a) b
  let eval := add (add (mul (mul (v 5) (v 1)) (v 1)) (mul (v 6) (v 1))) (v 7)
  let φ : SetFormula 0 := .allIn 5 (v 0) (.allIn 6 (v 0) (.allIn 7 (v 0)
    ((SetFormula.eq eval (v 2)).imp (.conj (.eq (v 5) (v 2)) (.conj (.eq (v 6) (v 2)) (.eq (v 7) (v 2)))))))
  let w : Fin 5 → M → M := ![S,x,fun _ => (0 : Pad N).1,fun _ => multiplication N,fun _ => addition N]
  have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) w
    (fun i => by fin_cases i <;> first | exact cs | exact cx | exact h.classMap_const _)
  simpa [AvoidsQuadratics,φ,w,v,eval,mul,add,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update,quadraticValue,Model.bin] using c

theorem avoidsQuadratics_exists {S κ : M} (s : SubsetOf r S (completion N)) (ok : OrdinalIn r κ)
    (inf : SubsetOf r N.set κ) (small : ¬CardLE h (h.powerSet N.set) κ) (bound : CardLE h S κ) :
    ∃ x, r x (completion N) ∧ AvoidsQuadratics N S x := by
  let D := h.product (h.product S S) S
  have sq := ModelOps.square_injection h N ok inf
  have pp : CardLE h (h.product D N.set) κ :=
    (((((bound.prod bound).trans sq).prod bound).trans sq).prod (CardLE.of_subset inf)).trans sq
  let a := h.first ∘ h.first
  let b := h.second ∘ h.first
  let c := h.second
  have coeffs {d : M} (hd : r d D) : r (a d) S ∧ r (b d) S ∧ r (c d) S := by
    obtain ⟨w,hw,z,hz,rfl⟩ := h.mem_product.1 hd
    obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hw
    simp [a,b,c,hx,hy,hz]
  obtain ⟨x,H⟩ := exists_avoiding_quadratics N (D:=D) (a:=a) (b:=b) (c:=c)
    (h.classMap_first.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second) h.classMap_second
    (fun _ hd => s _ (coeffs hd).1) (fun _ hd => s _ (coeffs hd).2.1) (fun _ hd => s _ (coeffs hd).2.2)
    (fun f i => small ((show CardLE h _ _ from ⟨f,i⟩).trans pp))
  refine ⟨x.1,x.2,fun s hs t ht u hu => ?_⟩
  have hd : r (h.opair (h.opair s t) u) D := h.pair_mem_product.2 ⟨h.pair_mem_product.2 ⟨hs,ht⟩,hu⟩
  simpa only [a,b,c,Function.comp_apply,h.first_pair,h.second_pair] using H _ hd

theorem range_small {θ f : M} (ot : OrdinalIn r θ) (min : ∀ i, r i θ → ∀ g, ¬ Surjection h i (h.powerSet N.set) g)
    {δ : M} (dθ : r δ θ) (F : IsFunction r δ (completion N) f) : ∃ κ,
      OrdinalIn r κ ∧ SubsetOf r N.set κ ∧ ¬CardLE h (h.powerSet N.set) κ ∧ CardLE h (h.range f) κ := by
  let cf := (h.classMap_const f).apply h h.classMap_id
  have ran : h.range f=h.classImage cf δ := h.extensional _ _ (fun x =>
    (InternalModule.FreeModule.word_range F).trans (h.mem_classImage cf _ _).symm)
  have bd : CardLE h (h.range f) δ := ran ▸ CardLE.image_le cf
  have small (i : M) (it : r i θ) : ¬CardLE h (h.powerSet N.set) i := by
    rintro ⟨v,j⟩
    let p := h.powerSet N.set
    have z : r h.emptySet p := (h.mem_powerSet _ _).2 (fun x hx => (h.not_mem_empty _ hx).elim)
    obtain ⟨g,cg,mem,left⟩ := ModelOps.left_inverse h ((h.classMap_const v).apply h h.classMap_id) ⟨_,z⟩ j.inj
    obtain ⟨_,t,ft,val,_⟩ := cg.onSet h i
    exact min _ it t ⟨h.IsFunction_of_values ft (fun y hy => val _ hy ▸ mem _),fun x hx =>
      ⟨_,h.value_mem j.func hx,(val _ (h.value_mem j.func hx)).trans (left x hx)⟩⟩
  have od := Model.ordinal_mem ot dθ
  rcases h.ordinal_trichotomy N.ordinal od with lt|same|gt
  · exact ⟨δ,od,od.1 _ lt,small δ dθ,bd⟩
  · exact ⟨δ,od,fun _ hi => same ▸ hi,small δ dθ,bd⟩
  · exact ⟨N.set,N.ordinal,fun _ hi => hi,fun ⟨g,j⟩ => ModelOps.not_injection_power_self h N.set g j,
      bd.trans (CardLE.of_subset (N.ordinal.1 _ gt))⟩

theorem family_over_adjoin (P : M → M → Prop) (cls : {p | P (adjoin N (h.range (h.first p))) (h.second p)} ∈ classes)
    (exists_point : ∀ S κ, SubsetOf r S (completion N) → OrdinalIn r κ → SubsetOf r N.set κ →
      ¬CardLE h (h.powerSet N.set) κ → CardLE h S κ → ∃ x, r x (completion N) ∧ P S x) :
    ∃ θ e w, OrdinalIn r θ ∧ Surjection h θ (h.powerSet N.set) e ∧
      IsFunction r θ (completion N) w ∧ ∀ δ, r δ θ → P (adjoin N (h.range (h.restrict w δ))) (h.value w δ) := by
  classical
  obtain ⟨θ,e,ot,onto,min⟩ := ModelOps.initial_ordinal h (h.powerSet N.set)
  let C := {p | r (h.second p) (completion N) ∧ P (adjoin N (h.range (h.first p))) (h.second p)}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    cls
  obtain ⟨x,cx,choose⟩ := h.choiceMap cc
  have rel (s a : M) : Rel r C s a ↔ r a (completion N) ∧ P (adjoin N (h.range s)) a := by simp [C,h.rel_iff]
  let next (s : M) := if r (x s) (completion N) then x s else (0 : Pad N).1
  have cnext : h.ClassMap next := Model.ClassMap.ite h (cx.membership h (h.classMap_const _)) cx (h.classMap_const _)
  have next_mem (s : M) : r (next s) (completion N) := by
    dsimp only [next]
    split_ifs with m
    · exact m
    · exact (0 : Pad N).2
  obtain ⟨v,cv,rec⟩ := ModelOps.ordinal_recursion h cnext
  have vm (i : M) (oi : OrdinalIn r i) : r (v i) (completion N) := by
    obtain ⟨s,_,_,_,eq⟩ := rec i oi
    exact eq ▸ next_mem s
  obtain ⟨_,w,fw,wv,_⟩ := cv.onSet h θ
  have W := h.IsFunction_of_values fw (fun δ hd => wv _ hd ▸ vm _ (Model.ordinal_mem ot hd))
  refine ⟨θ,e,w,ot,onto,W,fun δ dθ => ?_⟩
  have od := Model.ordinal_mem ot dθ
  obtain ⟨s,B,fs,sv,step⟩ := rec δ od
  have fs' := h.IsFunction_of_values fs (fun i hi => sv _ hi ▸ vm _ (Model.ordinal_mem od hi))
  have sub : SubsetOf r (h.range s) (completion N) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := (InternalModule.FreeModule.word_range fs').1 hy
    exact h.value_mem fs' hi
  obtain ⟨κ,ok,inf,small,bd⟩ := range_small N ot min dθ fs'
  obtain ⟨z,hz⟩ := exists_point _ κ (adjoin_subset N sub) ok inf small (adjoin_size N ok inf sub bd)
  have picked := (rel s _).1 (choose s ⟨z,(rel s _).2 hz⟩)
  have eqs : h.restrict w δ=s := h.function_ext (h.restrict_function (fun i hi => h.value_mem W (ot.1 δ dθ i hi))) fs'
    (fun i hi => (h.restrict_value w hi).trans ((wv i (ot.1 δ dθ i hi)).trans (sv _ hi).symm))
  rw [eqs,wv δ dθ,step,show next s=x s by simp only [next,if_pos picked.1]]
  exact picked.2

/-- A sequence of continuum length. At each stage the parameter avoids the nonzero
quadratics over the internal subring generated by the preceding parameters. -/
theorem exists_quadratic_family :
    ∃ θ e w, OrdinalIn r θ ∧ Surjection h θ (h.powerSet N.set) e ∧
      IsFunction r θ (completion N) w ∧
      ∀ δ, r δ θ → AvoidsQuadratics N (adjoin N (h.range (h.restrict w δ))) (h.value w δ) := by
  exact family_over_adjoin N (AvoidsQuadratics N)
    (avoidsQuadratics_class N ((h.classMap_first.comp h h.classMap_range).comp h (adjoin_class N)) h.classMap_second)
    (fun _ _ sub ok inf small bound => avoidsQuadratics_exists N sub ok inf small bound)

theorem not_mem_adjoin_of_avoids {S : M} (s : SubsetOf r S (completion N)) {x : Pad N}
    (avoid : AvoidsQuadratics N (adjoin N S) x.1) : ¬r x.1 (adjoin N S) := by
  intro m
  have z : r (0 : Pad N).1 (adjoin N S) := by simpa using integer_mem_adjoin N s 0
  have u : r (1 : Pad N).1 (adjoin N S) := by simpa using integer_mem_adjoin N s 1
  have neg : r (-1 : Pad N).1 (adjoin N S) := by simpa using integer_mem_adjoin N s (-1)
  have nm : r (-x).1 (adjoin N S) := by simpa using (add_mul_mem_adjoin N s neg m).2
  have van : quadraticValue N (0 : Pad N).1 (1 : Pad N).1 (-x).1 x.1=(0 : Pad N).1 :=
    (quadraticValue_eq N 0 1 (-x) x).trans (congrArg Subtype.val (by simp))
  exact one_ne_zero (Subtype.ext (avoid _ z _ u _ nm van).2.1 : (1 : Pad N)=0)

theorem quadratic_family_injective {θ w : M} (ot : OrdinalIn r θ) (fw : IsFunction r θ (completion N) w)
    (avoid : ∀ δ, r δ θ → AvoidsQuadratics N (adjoin N (h.range (h.restrict w δ))) (h.value w δ)) :
    Injection h θ (completion N) w := by
  have ne {a b : M} (bθ : r b θ) (ab : r a b) : h.value w a≠h.value w b := by
    let s := h.restrict w b
    have fn : IsFunction r b (completion N) s := h.restrict_function (fun i hi => h.value_mem fw (ot.1 b bθ i hi))
    have sub (x : M) (hx : r x (h.range s)) : r x (completion N) := by
      obtain ⟨i,hi,rfl⟩ := (InternalModule.FreeModule.word_range fn).1 hx
      exact h.value_mem fn hi
    intro eq
    let x : Pad N := ⟨h.value w b,h.value_mem fw bθ⟩
    apply not_mem_adjoin_of_avoids N sub (x:=x) (avoid b bθ)
    exact subset_adjoin N sub _ ((InternalModule.FreeModule.word_range fn).2 ⟨a,ab,(h.restrict_value w ab).trans eq⟩)
  refine ⟨fw,fun a ha b hb e => ?_⟩
  rcases h.ordinal_trichotomy (Model.ordinal_mem ot ha) (Model.ordinal_mem ot hb) with ab|same|ba
  · exact (ne hb ab e).elim
  · exact same
  · exact (ne ha ba e.symm).elim

/-- The sequence can be indexed by the model's continuum, with a coded well-order
inherited from θ. -/
theorem quadratic_family_of_continuum :
    ∃ θ g w, OrdinalIn r θ ∧ Injection h (h.powerSet N.set) θ g ∧ Injection h θ (completion N) w ∧
      ∀ δ, r δ θ → AvoidsQuadratics N (adjoin N (h.range (h.restrict w δ))) (h.value w δ) := by
  obtain ⟨θ,e,w,ot,onto,fw,avoid⟩ := exists_quadratic_family N
  obtain ⟨g,gi,_⟩ := onto.section_injection
  exact ⟨θ,g,w,ot,gi,quadratic_family_injective N ot fw avoid,avoid⟩

end
end Cotorsion.GBC.InternalPadic
