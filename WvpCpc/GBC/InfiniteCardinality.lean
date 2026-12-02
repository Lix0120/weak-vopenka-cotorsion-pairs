import WvpCpc.GBC.FiniteCardinality
import WvpCpc.GBC.NaturalPairing
import WvpCpc.GBC.WilsonFixedNaturals

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

private theorem succ_cancel {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b)
    (e : h.successor a = h.successor b) : a = b :=
  (h.union_successor oa).symm.trans ((congrArg h.unionSet e).trans (h.union_successor ob))

/-- An infinite initial ordinal is closed under successors. -/
theorem initial_succ_mem {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (initial : ∀ b, r b κ → ∀ f, ¬ Injection h κ b f) {a : M} (ha : r a κ) : r (h.successor a) κ := by
  classical
  have oa := Model.ordinal_mem ok ha
  have sub (x : M) (hx : r x (h.successor a)) : r x κ :=
    ((h.mem_successor _ _).1 hx).elim (fun e => e ▸ ha) (ok.1 a ha x)
  have cmp := (h.ordinal_subset (h.successor_ordinal oa) ok).1 sub
  rcases cmp with lt|eq
  · exact lt
  have aω : ¬r a N.set := fun an => h.mem_irrefl κ (eq ▸ inf _ (N.succ an))
  have natSub (n : M) (hn : r n N.set) : r n a :=
    ((h.mem_successor _ _).1 (eq.symm ▸ inf n hn)).resolve_left (fun e => aω (e ▸ hn))
  let lower (x : M) := if x = a then h.emptySet else if r x N.set then h.successor x else x
  have cl : h.ClassMap lower := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const a))
    (h.classMap_const _) (Model.ClassMap.ite h (h.classMap_id.membership h (h.classMap_const N.set))
      h.classMap_successor h.classMap_id)
  obtain ⟨_,f,ff,ev,_⟩ := cl.onSet h κ
  have old (x : M) (hx : r x κ) (ne : x ≠ a) : r x a :=
    ((h.mem_successor _ _).1 (eq.symm ▸ hx)).resolve_left ne
  have mem (x : M) (hx : r x κ) : r (lower x) a := by
    dsimp only [lower]
    split_ifs with e hn
    · exact natSub _ N.zero
    · exact natSub _ (N.succ hn)
    · exact old x hx e
  have inj (x : M) (hx : r x κ) (y : M) (hy : r y κ) (e : lower x=lower y) : x=y := by
    by_cases xa : x=a <;> by_cases ya : y=a <;> by_cases xn : r x N.set <;> by_cases yn : r y N.set <;>
      simp only [lower,xa,ya,xn,yn,if_true,if_false] at e
    all_goals first
      | exact xa.trans ya.symm
      | exact ((h.successor_ne_empty _) e.symm).elim
      | exact ((h.successor_ne_empty _) e).elim
      | exact (yn (e ▸ N.zero)).elim
      | exact (xn (e.symm ▸ N.zero)).elim
      | exact succ_cancel (Model.ordinal_mem ok hx) (Model.ordinal_mem ok hy) e
      | exact (yn (e ▸ N.succ xn)).elim
      | exact (xn (e.symm ▸ N.succ yn)).elim
      | exact e
  exact (initial a ha f ⟨h.IsFunction_of_values ff (fun x hx => ev _ hx ▸ mem x hx),
    fun x hx y hy e => inj x hx y hy (((ev _ hx).symm.trans e).trans (ev _ hy))⟩).elim

private theorem successor_iterates {κ : M} (closed : ∀ i, r i κ → r (h.successor i) κ) :
    ∃ f, IsFunction r N.set (h.functions κ κ) f ∧
      (∀ x, r x κ → h.bin f h.emptySet x = x) ∧
      ∀ n, r n N.set → ∀ a, r a κ → h.bin f (h.successor n) a = h.successor (h.bin f n a) := by
  obtain ⟨f,ff,z,s⟩ := N.recursion_with_parameter (h.identity_function κ) (h.classMap_second.comp h h.classMap_successor)
    (fun _ _ x hx => by simpa using closed x hx)
  exact ⟨f,ff,fun x hx => (z x hx).trans (h.identity_value hx),fun n hn a ha => by simpa using s n hn a ha⟩

private theorem different_iterates {κ D f : M} (ok : OrdinalIn r κ)
    (root : ∀ a, r a D → r a κ ∧ ∀ x, r x κ → h.successor x ≠ a)
    (ff : IsFunction r N.set (h.functions κ κ) f) (zero : ∀ a, r a κ → h.bin f h.emptySet a=a)
    (succ : ∀ n, r n N.set → ∀ a, r a κ → h.bin f (h.successor n) a = h.successor (h.bin f n a)) :
    ∀ n, r n N.set → ∀ a, r a D → ∀ m, r m N.set → ∀ b, r b D →
      h.bin f n a=h.bin f m b → n=m ∧ a=b := by
  let v := Expr.var (A:=ℕ)
  let val (n a : ℕ) : Expr ℕ := .app (.app (v 1) (v n)) (v a)
  let φ : SetFormula 0 := .allIn 4 (v 2) (.allIn 5 (v 3) (.allIn 6 (v 2)
    ((SetFormula.eq (val 0 4) (val 5 6)).imp (.conj (.eq (v 0) (v 5)) (.eq (v 4) (v 6))))))
  let w : Fin 4 → M → M := ![id,fun _ => f,fun _ => D,fun _ => N.set]
  let P := {n | ∀ a, r a D → ∀ m, r m N.set → ∀ b, r b D → h.bin f n a=h.bin f m b → n=m ∧ a=b}
  have cP : P ∈ classes := by
    have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) w
      (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
    simpa [P,φ,w,val,v,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,Function.update,Model.bin] using c
  have mem {a n : M} (ha : r a D) (hn : r n N.set) := h.bin_mem ff hn (root a ha).1
  apply N.induction_class cP
  · intro a ha m hm b hb eq
    rcases N.cases_ordinal m hm with rfl|⟨k,km,eqm⟩
    · exact ⟨rfl,(zero _ (root a ha).1).symm.trans (eq.trans (zero _ (root b hb).1))⟩
    · have hk := N.ordinal.1 m hm k km
      rw [zero a (root a ha).1,eqm,succ k hk b (root b hb).1] at eq
      exact ((root a ha).2 _ (mem hb hk) eq.symm).elim
  · intro n hn ih a ha m hm b hb eq
    rw [succ n hn a (root a ha).1] at eq
    rcases N.cases_ordinal m hm with rfl|⟨k,km,eqm⟩
    · rw [zero b (root b hb).1] at eq
      exact ((root b hb).2 _ (mem ha hn) eq).elim
    · have hk := N.ordinal.1 m hm k km
      rw [eqm,succ k hk b (root b hb).1] at eq
      obtain ⟨nk,ab⟩ := ih a ha k hk b hb (succ_cancel (Model.ordinal_mem ok (mem ha hn)) (Model.ordinal_mem ok (mem hb hk)) eq)
      exact ⟨(congrArg h.successor nk).trans eqm.symm,ab⟩

/-- Every ordinal below a successor-closed ordinal has a unique expression λ+n,
where λ is zero or limit and n is an internal natural number. -/
private theorem ordinal_blocks {κ : M} (ok : OrdinalIn r κ) (closed : ∀ i, r i κ → r (h.successor i) κ) :
    ∃ D f, Injection h (h.product N.set D) κ f ∧ Surjection h (h.product N.set D) κ f := by
  classical
  let S := h.classImage h.classMap_successor κ
  obtain ⟨D,mD⟩ := h.separation _ (h.class_neg (h.classMap_id.membership h (h.classMap_const S))) κ
  have root (a : M) (ha : r a D) : r a κ ∧ ∀ x, r x κ → h.successor x≠a :=
    ⟨((mD a).1 ha).1,fun x hx e => ((mD a).1 ha).2 ((h.mem_classImage _ _ _).2 ⟨x,hx,e⟩)⟩
  obtain ⟨F,fF,zF,sF⟩ := N.successor_iterates closed
  let A := h.product N.set D
  let k (p : M) := h.bin F (h.first p) (h.second p)
  have ck : h.ClassMap k := ((h.classMap_const F).apply h h.classMap_first).apply h h.classMap_second
  have mk (n a : M) : k (h.opair n a)=h.bin F n a := by simp [k]
  have mem {p : M} (hp : r p A) : r (k p) κ := by
    obtain ⟨n,hn,a,ha,rfl⟩ := h.mem_product.1 hp
    exact mk n a ▸ h.bin_mem fF hn (root a ha).1
  have unique := N.different_iterates ok root fF zF sF
  have inj {p q : M} (hp : r p A) (hq : r q A) (e : k p=k q) : p=q := by
    obtain ⟨n,hn,a,ha,rfl⟩ := h.mem_product.1 hp
    obtain ⟨m,hm,b,hb,rfl⟩ := h.mem_product.1 hq
    obtain ⟨eq,ab⟩ := unique n hn a ha m hm b hb ((mk _ _).symm.trans (e.trans (mk _ _)))
    exact congrArg₂ h.opair eq ab
  let R := h.classImage ck A
  have atRoot {a : M} (aD : r a D) : r a R := (h.mem_classImage _ _ _).2
    ⟨h.opair h.emptySet a,h.pair_mem_product.2 ⟨N.zero,aD⟩,(mk _ _).trans (zF a (root a aD).1)⟩
  have next {x : M} (hx : r x R) : r (h.successor x) R := by
    obtain ⟨p,hp,rfl⟩ := (h.mem_classImage _ _ _).1 hx
    obtain ⟨n,hn,a,ha,rfl⟩ := h.mem_product.1 hp
    exact (h.mem_classImage _ _ _).2 ⟨h.opair (h.successor n) a,h.pair_mem_product.2 ⟨N.succ hn,ha⟩,
      (mk _ _).trans ((sF n hn a (root a ha).1).trans (congrArg h.successor (mk _ _).symm))⟩
  have onto {x : M} (hx : r x κ) : r x R := by
    by_contra no
    let C := {z | r z κ ∧ ¬ r z R}
    have cC : C ∈ classes := h.class_conj (h.classMap_id.membership h (h.classMap_const κ))
      (h.class_neg (h.classMap_id.membership h (h.classMap_const R)))
    obtain ⟨a,ha,min⟩ := h.class_foundation cC ⟨x,hx,no⟩
    by_cases successor : r a S
    · obtain ⟨b,hb,rfl⟩ := (h.mem_classImage _ _ _).1 successor
      have prev : r b R := by
        by_contra missing
        exact min b ((h.mem_successor _ _).2 (Or.inl rfl)) ⟨hb,missing⟩
      exact ha.2 (next prev)
    · exact ha.2 (atRoot ((mD a).2 ⟨ha.1,successor⟩))
  obtain ⟨_,f,ff,ev,_⟩ := ck.onSet h A
  have fn := h.IsFunction_of_values ff (fun p hp => ev p hp ▸ mem hp)
  refine ⟨D,f,⟨fn,fun p hp q hq e => inj hp hq ((ev p hp).symm.trans (e.trans (ev q hq)))⟩,fn,fun x hx => ?_⟩
  obtain ⟨p,hp,e⟩ := (h.mem_classImage _ _ _).1 (onto hx)
  exact ⟨p,hp,(ev p hp).trans e⟩

/-- The model contains an injection ω × κ → κ for every limit ordinal κ. -/
theorem product_injection_of_limit {κ : M} (ok : OrdinalIn r κ)
    (closed : ∀ i, r i κ → r (h.successor i) κ) : ∃ f, Injection h (h.product N.set κ) κ f := by
  obtain ⟨D,f,fi,fs⟩ := N.ordinal_blocks ok closed
  obtain ⟨g,gi,_⟩ := fs.section_injection
  let A := h.product N.set κ
  let coords (p : M) := h.value g (h.second p)
  let nums (p : M) := h.opair (h.first p) (h.first (coords p))
  let block (p : M) := h.opair (N.pair (nums p)) (h.second (coords p))
  have cc : h.ClassMap coords := (h.classMap_const g).apply h h.classMap_second
  have cn : h.ClassMap nums := h.classMap_first.pair h (cc.comp h h.classMap_first)
  have cb : h.ClassMap block := (cn.comp h N.pair_class).pair h (cc.comp h h.classMap_second)
  have domain {p : M} (hp : r p A) : r (h.first p) N.set ∧ r (h.second p) κ ∧ p=h.opair (h.first p) (h.second p) := by
    obtain ⟨n,hn,x,hx,rfl⟩ := h.mem_product.1 hp
    simp [hn,hx]
  have coord {p : M} (hp : r p A) : r (h.first (coords p)) N.set ∧ r (h.second (coords p)) D ∧
      coords p=h.opair (h.first (coords p)) (h.second (coords p)) := by
    have e : r (coords p) (h.product N.set D) := h.value_mem gi.func (domain hp).2.1
    obtain ⟨n,hn,x,hx,eq⟩ := h.mem_product.1 e
    simp [eq,hn,hx]
  have nn {p : M} (hp : r p A) : r (nums p) (h.product N.set N.set) := h.pair_mem_product.2 ⟨(domain hp).1,(coord hp).1⟩
  have mem {p : M} (hp : r p A) : r (block p) (h.product N.set D) :=
    h.pair_mem_product.2 ⟨N.pair_mem (nn hp),(coord hp).2.1⟩
  obtain ⟨_,t,ft,val,_⟩ := cb.onSet h A
  have ti : Injection h A (h.product N.set D) t := by
    refine ⟨h.IsFunction_of_values ft (fun p hp => val _ hp ▸ mem hp),fun p hp q hq eq => ?_⟩
    have e := h.opair_inj ((val p hp).symm.trans (eq.trans (val q hq)) : block p=block q)
    obtain ⟨np,nt⟩ := h.opair_inj (N.pair_injective (nn hp) (nn hq) e.1)
    have same : coords p=coords q := (coord hp).2.2.trans ((congrArg₂ h.opair nt e.2).trans (coord hq).2.2.symm)
    have x := gi.inj _ (domain hp).2.1 _ (domain hq).2.1 same
    exact (domain hp).2.2.trans ((congrArg₂ h.opair np x).trans (domain hq).2.2.symm)
  exact ⟨_,ti.then_inj fi⟩

/-- The internal cardinal bound |ω × κ| ≤ κ at every infinite initial ordinal. -/
theorem product_injection_of_initial {κ : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (initial : ∀ b, r b κ → ∀ f, ¬ Injection h κ b f) :
    ∃ f, Injection h (h.product N.set κ) κ f :=
  N.product_injection_of_limit ok (fun _ hi => N.initial_succ_mem ok inf initial hi)

end
end Cotorsion.GBC.Wilson.NaturalNumbers
