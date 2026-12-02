import WvpCpc.GBC.AdicPowers
import WvpCpc.GBC.PullbackExtensions

namespace Cotorsion.GBC.InternalPadic
open Wilson InverseSystem.Material InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

def power (n : N.Element) : Element N := natHom N (N.powTwo n)

def powerValue (n : M) := h.value (h.quotientMap (pairs N) (equivalence N)) (h.opair (h.value N.powers n) h.emptySet)
theorem power_class : h.ClassMap (powerValue N) :=
  (h.classMap_const _).apply h (((h.classMap_const N.powers).apply h h.classMap_id).pair h (h.classMap_const h.emptySet))

theorem power_val (n : N.Element) : powerValue N n.1=(power N n).1 := h.quotientMap_value (encode_mem N (N.powTwo n,0))

def Congruent (n a b : M) := ∃ k, r k (carrier N) ∧ h.bin (add N) a (h.bin (mul N) (powerValue N n) k)=b

theorem congruent_iff (n : N.Element) (a b : Element N) : Congruent N n.1 a.1 b.1 ↔ power N n ∣ b-a := by
  constructor
  · rintro ⟨k,m,e⟩
    let l : Element N := ⟨k,m⟩
    refine ⟨l,sub_eq_iff_eq_add.2 ?_⟩
    rw [power_val] at e
    exact (Subtype.ext e : a+power N n*l=b).symm.trans (add_comm a (power N n*l))
  · rintro ⟨k,e⟩
    exact ⟨k.1,k.2,by rw [power_val]; exact congrArg Subtype.val ((add_comm a _).trans (sub_eq_iff_eq_add.1 e).symm)⟩

def Coherent (f : M) := ∀ i, r i N.set → ∀ j, r j N.set → r i j → Congruent N i (h.value f i) (h.value f j)
def Same (f g : M) := ∀ i, r i N.set → Congruent N i (h.value f i) (h.value g i)

private def congrForm (i a b z : Expr ℕ) (k : ℕ) : SetFormula 1 :=
  let v := Expr.var (A:=ℕ)
  .ex k (.conj (.pred 0 (.pair i (v k))) (.exIn (k+1) z (.eq (.app (.app (v 5) a) (.app (.app (v 6) (v k)) (v (k+1)))) b)))

theorem congruent_class {n a b : M → M} (cn : h.ClassMap n) (ca : h.ClassMap a) (cb : h.ClassMap b) :
    {x | Congruent N (n x) (a x) (b x)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := .exIn 7 (v 0) (.eq (.app (.app (v 1) (v 2)) (.app (.app (v 3) (v 4)) (v 7))) (v 5))
  let fs : Fin 6 → M → M := ![fun _ => carrier N,fun _ => add N,a,fun _ => mul N,powerValue N ∘ n,b]
  have c := h.formula_class φ (K:=Fin.elim0) (fun j => j.elim0) fs (fun j => by fin_cases j <;> first | exact h.classMap_const _ | exact ca | exact cn.comp h (power_class N) | exact cb)
  exact c

private theorem coherent_class : {p | Coherent N p} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := .allIn 7 (v 0) (.allIn 8 (v 0) ((SetFormula.mem (v 7) (v 8)).imp (congrForm (v 7) (.app (v 1) (v 7)) (.app (v 1) (v 8)) (v 2) 9)))
  let fs : Fin 7 → M → M := ![fun _ => N.set,id,fun _ => carrier N,fun _ => h.emptySet,fun _ => h.emptySet,fun _ => add N,fun _ => mul N]
  have c := h.formula_class φ (K:=fun _ => h.classGraph (powerValue N)) (fun _ => power_class N) fs (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
  have graph (x y : M) : h.opair x y ∈ h.classGraph (powerValue N) ↔ y=powerValue N x := (h.rel_iff _).symm.trans h.rel_classGraph
  convert c using 1
  ext p
  simp [φ,fs,v,Coherent,Congruent,congrForm,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,graph,Model.bin]
  rfl

private theorem same_class : {p | Same N (h.first p) (h.second p)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := .allIn 7 (v 0) (congrForm (v 7) (.app (v 1) (v 7)) (.app (v 3) (v 7)) (v 2) 9)
  let fs : Fin 7 → M → M := ![fun _ => N.set,h.first,fun _ => carrier N,h.second,fun _ => h.emptySet,fun _ => add N,fun _ => mul N]
  have c := h.formula_class φ (K:=fun _ => h.classGraph (powerValue N)) (fun _ => power_class N) fs (fun i => by fin_cases i <;> first | exact h.classMap_first | exact h.classMap_second | exact h.classMap_const _)
  have graph (x y : M) : h.opair x y ∈ h.classGraph (powerValue N) ↔ y=powerValue N x := (h.rel_iff _).symm.trans h.rel_classGraph
  convert c using 1
  ext p
  simp [φ,fs,v,Same,Congruent,congrForm,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,graph,Model.bin]
  rfl

def sequences := (h.separation _ (coherent_class N) (h.functions N.set (carrier N))).choose
theorem mem_sequences {x : M} : r x (sequences N) ↔ IsFunction r N.set (carrier N) x ∧ Coherent N x := by
  simpa only [sequences,h.mem_functions,Set.mem_setOf_eq] using (h.separation _ (coherent_class N) (h.functions N.set (carrier N))).choose_spec x

abbrev Seq := {x : M // r x (sequences N)}
def atIndex (x : Seq N) (n : N.Element) : Element N := ⟨_,h.value_mem ((mem_sequences N).1 x.2).1 n.2⟩

theorem coherent (x : Seq N) (n m : N.Element) (lt : r n.1 m.1) : power N n ∣ atIndex N x m-atIndex N x n :=
  (congruent_iff N n _ _).1 (((mem_sequences N).1 x.2).2 _ n.2 _ m.2 lt)

def relation := (h.separation _ (same_class N) (h.product (sequences N) (sequences N))).choose
theorem related (x y : Seq N) : r (h.opair x.1 y.1) (relation N) ↔ ∀ n : N.Element, power N n ∣ atIndex N y n-atIndex N x n := by
  rw [relation,(h.separation _ (same_class N) _).choose_spec,and_iff_right (h.pair_mem_product.2 ⟨x.2,y.2⟩)]
  change Same N (h.first _) (h.second _) ↔ _
  rw [h.first_pair,h.second_pair]
  exact ⟨fun e n => (congruent_iff N n _ _).1 (e _ n.2),fun e n hn => (congruent_iff N ⟨n,hn⟩ _ _).2 (e ⟨n,hn⟩)⟩

theorem setoid : h.SetoidOn (sequences N) (relation N) where
  refl x hx := (related N ⟨x,hx⟩ ⟨x,hx⟩).2 (fun n => by simp)
  symm x hx y hy m := (related N ⟨y,hy⟩ ⟨x,hx⟩).2 (fun n => by simpa only [neg_sub] using dvd_neg.2 ((related N ⟨x,hx⟩ ⟨y,hy⟩).1 m n))
  trans x hx y hy z hz xy yz := (related N ⟨x,hx⟩ ⟨z,hz⟩).2 (fun n => by
    simpa only [sub_add_sub_cancel] using dvd_add ((related N ⟨y,hy⟩ ⟨z,hz⟩).1 yz n) ((related N ⟨x,hx⟩ ⟨y,hy⟩).1 xy n))

/-- The completion of the model's integers for the powers of two. -/
def completion := h.quotient (sequences N) (relation N)
def ofSeq (x : Seq N) := h.relationClass (sequences N) (relation N) x.1
theorem ofSeq_mem (x : Seq N) : r (ofSeq N x) (completion N) := h.mem_quotient.2 ⟨_,x.2,rfl⟩
theorem represents {z : M} (m : r z (completion N)) : ∃ x : Seq N, z=ofSeq N x := by
  obtain ⟨x,hx,rfl⟩ := h.mem_quotient.1 m
  exact ⟨⟨x,hx⟩,rfl⟩

theorem ofSeq_eq (x y : Seq N) : ofSeq N x=ofSeq N y ↔ ∀ n : N.Element, power N n ∣ atIndex N y n-atIndex N x n :=
  (h.relationClass_eq (setoid N) x.2 y.2).trans (related N x y)

def const (a : Element N) : Seq N := by
  let f := h.table h.first h.classMap_first a.1 N.set
  have ev (n : M) (hn : r n N.set) : h.value f n=a.1 := by simp [f,h.table_val _ _ _ _ hn]
  refine ⟨f,?_⟩
  obtain ⟨_,ff,_⟩ := h.table_function h.classMap_first a.1 N.set
  refine (mem_sequences N).2 ⟨h.IsFunction_of_values ff (fun n hn => ev n hn ▸ a.2),fun n hn m hm _ => ?_⟩
  rw [ev n hn,ev m hm]
  exact (congruent_iff N ⟨n,hn⟩ a a).2 (by simp)

@[simp] theorem atIndex_const (a : Element N) (n : N.Element) : atIndex N (const N a) n=a :=
  Subtype.ext (by change h.value (h.table h.first h.classMap_first a.1 N.set) n.1=a.1; simp [h.table_val _ _ _ _ n.2])

def ofInteger (a : Element N) := ofSeq N (const N a)

theorem ofInteger_injective : Function.Injective (ofInteger N) := by
  intro a b e
  have dv := (ofSeq_eq N _ _).1 e
  simp only [atIndex_const] at dv
  exact (sub_eq_zero.1 (two_adically_separated N (b-a) dv)).symm

end
end Cotorsion.GBC.InternalPadic
