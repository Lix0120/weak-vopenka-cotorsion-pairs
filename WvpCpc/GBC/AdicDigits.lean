import WvpCpc.GBC.AdicDivisors

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)

theorem bounded_induction {P : Set M} (cp : P ∈ classes) {a b : N.Element} (ab : r a.1 b.1 ∨ a=b)
    (base : a.1 ∈ P) (step : ∀ k : N.Element, (r a.1 k.1 ∨ a=k) → r k.1 b.1 → k.1 ∈ P → h.successor k.1 ∈ P) : b.1 ∈ P := by
  let Q := {x | (r a.1 x ∨ a.1=x) → (r x b.1 ∨ x=b.1) → x ∈ P}
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := ((SetFormula.mem (v 1) (v 0)).disj (.eq (v 1) (v 0))).imp
    (((SetFormula.mem (v 0) (v 2)).disj (.eq (v 0) (v 2))).imp (.pred 0 (v 0)))
  let fs : Fin 3 → M → M := ![id,fun _ => a.1,fun _ => b.1]
  have cq : Q ∈ classes := h.formula_class φ (K:=fun _ => P) (fun _ => cp) fs (fun j => by fin_cases j <;> first | exact h.classMap_id | exact h.classMap_const _)
  have z : h.emptySet ∈ Q := by
    rintro (m|e) _
    · exact (h.not_mem_empty _ m).elim
    · exact e ▸ base
  have s (k : M) (hk : r k N.set) (ih : k ∈ Q) : h.successor k ∈ Q := by
    rintro (m|e) kb
    · have ak := ((h.mem_successor _ _).1 m).symm
      have lt : r k b.1 := kb.elim (fun q => (Model.ordinal_mem N.ordinal b.2).1 _ q _ ((h.mem_successor _ _).2 (Or.inl rfl))) (fun q => q ▸ (h.mem_successor _ _).2 (Or.inl rfl))
      exact step ⟨k,hk⟩ (ak.imp_right Subtype.ext) lt (ih ak (Or.inl lt))
    · exact e ▸ base
  exact N.induction_class cq z s b.1 b.2 (ab.imp_right (congrArg Subtype.val)) (Or.inr rfl)

end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.InternalPadic
open InverseSystem.Material Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section
open Classical

private def step (p : M) :=
  let i := h.first (h.second p)
  let z := h.second (h.second p)
  h.opair (h.successor i) (if r i (h.first p) then h.bin (add N) z (powerValue N i) else z)

private theorem step_class : h.ClassMap (step N) := by
  let i := h.classMap_second.comp h h.classMap_first
  let z := h.classMap_second.comp h h.classMap_second
  exact (i.comp h h.classMap_successor).pair h (Model.ClassMap.ite h (i.membership h h.classMap_first)
    (((h.classMap_const _).apply h z).apply h (i.comp h (power_class N))) z)

private theorem digits_exist : ∃ T, IsFunction r N.set (h.functions (h.powerSet N.set) (h.product N.set (carrier N))) T ∧
    (∀ S, r S (h.powerSet N.set) → h.bin T h.emptySet S=h.opair h.emptySet (zero N)) ∧
    ∀ n, r n N.set → ∀ S, r S (h.powerSet N.set) → h.bin T (h.successor n) S=step N (h.opair S (h.bin T n S)) := by
  let z := h.opair h.emptySet (zero N)
  let U := h.powerSet N.set
  have base : IsFunction r U (h.product N.set (carrier N)) (constantMap h U z) := by
    obtain ⟨_,ff,_⟩ := h.table_function (h.classMap_const z) h.emptySet U
    exact h.IsFunction_of_values ff (fun s hs => by rw [constantMap_value h z hs]; exact h.pair_mem_product.2 ⟨N.zero,(axioms N).zero_mem⟩)
  obtain ⟨T,fT,zT,sT⟩ := N.recursion_with_parameter base (step_class N) (fun s _ p hp => by
    obtain ⟨i,hi,t,ht,rfl⟩ := h.mem_product.1 hp
    simp only [step,h.first_pair,h.second_pair]
    apply h.pair_mem_product.2
    refine ⟨N.succ hi,?_⟩
    split_ifs
    · exact h.bin_mem (add_function N) ht ((power_val N ⟨i,hi⟩).symm ▸ (power N ⟨i,hi⟩).2)
    · exact ht)
  exact ⟨T,fT,fun s hs => (zT s hs).trans (constantMap_value h _ hs),sT⟩

private def T := (digits_exist N).choose
private theorem T_zero {S : M} (s : r S (h.powerSet N.set)) : h.bin (T N) h.emptySet S=h.opair h.emptySet (zero N) :=
  (digits_exist N).choose_spec.2.1 S s
private theorem T_succ {S n : M} (hn : r n N.set) (s : r S (h.powerSet N.set)) :
    h.bin (T N) (h.successor n) S=step N (h.opair S (h.bin (T N) n S)) := (digits_exist N).choose_spec.2.2 n hn S s
private theorem T_class (S : M) : h.ClassMap (fun n => h.bin (T N) n S) := ((h.classMap_const _).apply h h.classMap_id).apply h (h.classMap_const S)
private theorem T_first {S : M} (s : r S (h.powerSet N.set)) : ∀ n, r n N.set → h.first (h.bin (T N) n S)=n := by
  apply N.induction_eq ((T_class N S).comp h h.classMap_first) h.classMap_id
  · exact (congrArg h.first (T_zero N s)).trans (h.first_pair _ _)
  · intro i hi e
    change h.first (h.bin (T N) (h.successor i) S)=h.successor i
    change h.first (h.bin (T N) i S)=i at e
    rw [T_succ N hi s]
    simp only [step,h.first_pair,h.second_pair,e]

private def row (p : M) := h.second (h.bin (T N) (h.second p) (h.first p))
private theorem row_class : h.ClassMap (row N) := (((h.classMap_const _).apply h h.classMap_second).apply h h.classMap_first).comp h h.classMap_second

def partialSums (S : M) := h.table (row N) (row_class N) S N.set
theorem partialSums_class : h.ClassMap (partialSums N) := (row_class N).table h (h.classMap_const _)

private theorem partialSums_val {S n : M} (m : r n N.set) : h.value (partialSums N S) n=h.second (h.bin (T N) n S) := by simp [partialSums,row,h.table_val _ _ _ _ m]
private theorem partialSums_function {S : M} (s : r S (h.powerSet N.set)) : IsFunction r N.set (carrier N) (partialSums N S) := by
  obtain ⟨_,ff,_⟩ := h.table_function (row_class N) S N.set
  apply h.IsFunction_of_values ff
  intro n hn
  obtain ⟨_,_,z,hz,eq⟩ := h.mem_product.1 (h.bin_mem (digits_exist N).choose_spec.1 hn s)
  change h.bin (T N) n S=_ at eq
  change r (h.value (partialSums N S) n) _
  rw [partialSums_val N hn,eq,h.second_pair]
  exact hz

def digitSum {S : M} (s : r S (h.powerSet N.set)) (n : N.Element) : Element N :=
  ⟨_,h.value_mem (partialSums_function N s) n.2⟩

theorem digitSum_zero {S : M} (s : r S (h.powerSet N.set)) : digitSum N s 0=0 := by
  apply Subtype.ext
  exact (partialSums_val N N.zero).trans ((congrArg h.second ((digits_exist N).choose_spec.2.1 S s)).trans (h.second_pair _ _))

theorem digitSum_succ {S : M} (s : r S (h.powerSet N.set)) (n : N.Element) :
    digitSum N s (n+1)=if r n.1 S then digitSum N s n+power N n else digitSum N s n := by
  apply Subtype.ext
  change h.value (partialSums N S) (n+1).1=_
  rw [N.succ_val n,partialSums_val N (N.succ n.2),T_succ N n.2 s]
  simp only [step,h.first_pair,h.second_pair,T_first N s _ n.2,power_val N n]
  split_ifs
  · exact congrArg (fun k => h.bin (add N) k (power N n).1) (partialSums_val N n.2).symm
  · exact (partialSums_val N n.2).symm

theorem partialSums_mem {S : M} (s : r S (h.powerSet N.set)) : r (partialSums N S) (sequences N) := by
  refine (mem_sequences N).2 ⟨partialSums_function N s,fun i hi j hj lt => ?_⟩
  let a : N.Element := ⟨i,hi⟩
  let b : N.Element := ⟨j,hj⟩
  let P := {n | Congruent N i (h.value (partialSums N S) i) (h.value (partialSums N S) n)}
  have cp : P ∈ classes := congruent_class N (h.classMap_const _) (h.classMap_const _) ((h.classMap_const _).apply h h.classMap_id)
  have iff (t : N.Element) : t.1 ∈ P ↔ power N a ∣ digitSum N s t-digitSum N s a := congruent_iff N a (digitSum N s a) (digitSum N s t)
  apply N.bounded_induction cp (a:=a) (b:=b) (Or.inl lt) ((iff a).2 (by simp))
  intro k ak _ ih
  have m : power N a ∣ power N k := ak.elim (power_dvd N) (fun e => e ▸ dvd_refl _)
  have next : (k+1).1 ∈ P := (iff _).2 (by
    rw [digitSum_succ]
    split_ifs
    · convert dvd_add ((iff k).1 ih) m using 1; ring
    · exact (iff k).1 ih)
  exact N.succ_val k ▸ next

def binary (S : M) := h.relationClass (sequences N) (relation N) (partialSums N S)

theorem binary_mem {S : M} (s : r S (h.powerSet N.set)) : r (binary N S) (completion N) := ofSeq_mem N ⟨_,partialSums_mem N s⟩

theorem binary_class : h.ClassMap (binary N) := h.classMap_relationClass (h.classMap_const _) (h.classMap_const _) (partialSums_class N)

private theorem first_difference {S T : M} (s : r S (h.powerSet N.set)) (t : r T (h.powerSet N.set)) (ne : S≠T) :
    ∃ n : N.Element, (¬(r n.1 S ↔ r n.1 T)) ∧ ∀ i, r i n.1 → (r i S ↔ r i T) := by
  let P := {i | ¬(r i S ↔ r i T)}
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := ((SetFormula.mem (v 0) (v 1)).iff (.mem (v 0) (v 2))).imp .falsum
  let fs : Fin 3 → M → M := ![id,fun _ => S,fun _ => T]
  have cp : P ∈ classes := by
    have cl := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
    exact cl
  have ex : ∃ i, i ∈ P := by by_contra! eq; exact ne (h.extensional _ _ (fun i => not_not.1 (eq i)))
  obtain ⟨n,bad,least⟩ := h.class_foundation cp ex
  have wn : r n N.set := by
    by_cases m : r n S
    · exact (h.mem_powerSet _ _).1 s _ m
    · by_contra notin
      exact bad (iff_of_false m (fun nt => notin ((h.mem_powerSet _ _).1 t _ nt)))
  exact ⟨⟨n,wn⟩,bad,fun i hi => not_not.1 (least i hi)⟩

theorem binary_injective {S T : M} (s : r S (h.powerSet N.set)) (t : r T (h.powerSet N.set)) (eq : binary N S=binary N T) : S=T := by
  by_contra ne
  obtain ⟨n,bad,least⟩ := first_difference N s t ne
  have initial : digitSum N s n=digitSum N t n := by
    let P := {k | h.value (partialSums N S) k=h.value (partialSums N T) k}
    have c : P ∈ classes := ((h.classMap_const _).apply h h.classMap_id).equalizer h ((h.classMap_const _).apply h h.classMap_id)
    have z : (0 : N.Element).1 ∈ P := congrArg Subtype.val ((digitSum_zero N s).trans (digitSum_zero N t).symm)
    have le : r (0 : N.Element).1 n.1 ∨ 0=n :=
      ((h.ordinal_subset h.empty_ordinal (Model.ordinal_mem N.ordinal n.2)).1 (fun j hj => (h.not_mem_empty j hj).elim)).imp_right Subtype.ext
    exact Subtype.ext (N.bounded_induction c le z (fun k _ kn ih => by
      have e : digitSum N s k=digitSum N t k := Subtype.ext ih
      have suc : digitSum N s (k+1)=digitSum N t (k+1) := by rw [digitSum_succ,digitSum_succ,e]; simp only [least _ kn]
      have m : (k+1).1 ∈ P := congrArg Subtype.val suc
      exact N.succ_val k ▸ m))
  have cmp : power N (n+1) ∣ digitSum N t (n+1)-digitSum N s (n+1) :=
    (ofSeq_eq N ⟨_,partialSums_mem N s⟩ ⟨_,partialSums_mem N t⟩).1 eq (n+1)
  rw [digitSum_succ,digitSum_succ,initial] at cmp
  by_cases ns : r n.1 S
  · have nt : ¬r n.1 T := fun nt => bad (iff_of_true ns nt)
    exact power_succ_not_dvd N n (dvd_neg.1 (by simpa [ns,nt] using cmp))
  · have nt : r n.1 T := not_not.1 (fun nt => bad (iff_of_false ns nt))
    exact power_succ_not_dvd N n (by simpa [ns,nt] using cmp)

/-- A coded injection of the power set of the model's ω into its 2-adic integers. -/
theorem continuum_le : ∃ f, Injection h (h.powerSet N.set) (completion N) f := by
  obtain ⟨_,f,ff,ev,_⟩ := (binary_class N).onSet h (h.powerSet N.set)
  exact ⟨f,h.IsFunction_of_values ff (fun x hx => ev x hx ▸ binary_mem N hx),fun x hx y hy e => binary_injective N hx hy ((ev x hx).symm.trans (e.trans (ev y hy)))⟩

end
end Cotorsion.GBC.InternalPadic
