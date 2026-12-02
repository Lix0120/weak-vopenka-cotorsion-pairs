import WvpCpc.GBC.NaturalPairing
import WvpCpc.GBC.IntegerScalars

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem predecessor {x : N.Element} (ne : x≠0) : ∃ t, x=t+1 := by
  rcases h.ordinal_trichotomy h.empty_ordinal (Model.ordinal_mem N.ordinal x.2) with lt|eq|lt
  · obtain ⟨k,e⟩ := N.gap (a:=(0 : N.Element)) (b:=x) lt
    exact ⟨k,by simpa using e⟩
  · exact (ne (Subtype.ext eq.symm)).elim
  · exact (h.not_mem_empty _ lt).elim

private theorem powers_exist : ∃ f, IsFunction r N.set N.set f ∧ h.value f h.emptySet=h.successor h.emptySet ∧
    ∀ n, r n N.set → h.value f (h.successor n)=N.plus (h.value f n) (h.value f n) := by
  obtain ⟨_,f,ff,z,s⟩ := N.iteration (N.plus_class h.classMap_id h.classMap_id) (h.successor h.emptySet)
  have valid := N.induction_class (((h.classMap_const f).apply h h.classMap_id).membership h (h.classMap_const N.set))
    (show r (h.value f h.emptySet) N.set from z ▸ N.succ N.zero)
    (fun n hn ih => show r (h.value f (h.successor n)) N.set from s n hn ▸ N.plus_mem ih ih)
  exact ⟨f,h.IsFunction_of_values ff valid,z,s⟩

def powers := N.powers_exist.choose
theorem powers_function : IsFunction r N.set N.set N.powers := N.powers_exist.choose_spec.1

def powTwo (n : N.Element) : N.Element := ⟨_,h.value_mem N.powers_function n.2⟩

@[simp] theorem powTwo_zero : N.powTwo 0=1 := Subtype.ext N.powers_exist.choose_spec.2.1

theorem succ_val (n : N.Element) : (n+1).1=h.successor n.1 := (N.plus_succ n.2 N.zero).trans (congrArg h.successor (N.plus_zero n.2))

theorem powTwo_succ (n : N.Element) : N.powTwo (n+1)=N.powTwo n+N.powTwo n :=
  Subtype.ext ((congrArg (h.value N.powers) (N.succ_val n)).trans (N.powers_exist.choose_spec.2.2 _ n.2))

/-- The internal power of two at n is at least n+1. -/
theorem powTwo_bound (n : N.Element) : ∃ k : N.Element, N.powTwo n=(n+1)+k := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := .exIn 5 (v 0) (.eq (.app (v 1) (v 2)) (.app (.app (v 3) (v 4)) (v 5)))
  let fs : Fin 5 → M → M := ![fun _ => N.set,fun _ => N.powers,id,fun _ => N.addition,h.successor]
  let P := {x | ∃ k, r k N.set ∧ h.value N.powers x=N.plus (h.successor x) k}
  have cP : P ∈ classes := by
    have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) fs (fun i => by fin_cases i <;> first | exact h.classMap_const _ | exact h.classMap_id | exact h.classMap_successor)
    exact c
  have eq (n : N.Element) : n.1 ∈ P ↔ ∃ k : N.Element, N.powTwo n=(n+1)+k := by
    constructor
    · rintro ⟨k,hk,m⟩
      refine ⟨⟨k,hk⟩,Subtype.ext ?_⟩
      change h.value N.powers n.1=N.plus (n+1).1 k
      rwa [N.succ_val n]
    · rintro ⟨k,m⟩
      refine ⟨k.1,k.2,?_⟩
      exact (congrArg Subtype.val m).trans (congrArg (fun d => N.plus d k.1) (N.succ_val n))
  apply (eq n).1
  apply N.induction_class cP ((eq 0).2 ⟨0,by simp⟩) _ _ n.2
  intro t ht ih
  let a : N.Element := ⟨t,ht⟩
  obtain ⟨k,e⟩ := (eq a).1 ih
  have step := (eq (a+1)).2 ⟨a+k+k,by rw [N.powTwo_succ,e]; ring⟩
  exact N.succ_val a ▸ step

end
end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.InternalInteger
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

def natHom : N.Element →+* Element N where
  toFun a := ⟨ofNat N a,ofPair_mem N _⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Subtype.ext (by
    change ofPair N (a+b,0)=h.bin (add N) (ofPair N (a,0)) (ofPair N (b,0))
    rw [add_ofPair]; simp [sumRep])
  map_mul' a b := Subtype.ext (by
    change ofPair N (a*b,0)=h.bin (mul N) (ofPair N (a,0)) (ofPair N (b,0))
    rw [mul_ofPair]; simp [prodRep])

theorem natHom_injective : Function.Injective (natHom N) := fun _ _ e => ofNat_injective N (congrArg Subtype.val e)

theorem nat_or_neg (x : Element N) : ∃ n : N.Element, x=natHom N n ∨ x= -natHom N n := by
  obtain ⟨⟨a,b⟩,e⟩ := represents N x.2
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal a.2) (Model.ordinal_mem N.ordinal b.2) with lt|eq|gt
  · obtain ⟨k,hk⟩ := N.gap lt
    refine ⟨k+1,Or.inr (eq_neg_iff_add_eq_zero.2 (Subtype.ext ?_))⟩
    change h.bin (add N) x.1 (ofPair N (k+1,0))=ofPair N (0,0)
    rw [e,add_ofPair]
    apply (ofPair_eq N).2
    simp only [Same,sumRep,add_zero,zero_add]
    rw [hk]
    abel
  · refine ⟨0,Or.inl (Subtype.ext (e.trans ((ofPair_eq N).2 ?_)))⟩
    simpa [Same] using (Subtype.ext eq : a=b)
  · obtain ⟨k,hk⟩ := N.gap gt
    refine ⟨k+1,Or.inl (Subtype.ext (e.trans ((ofPair_eq N).2 ?_)))⟩
    simp only [Same,add_zero]
    rw [hk]
    abel

theorem two_adically_separated (x : Element N) (divides : ∀ n : N.Element, natHom N (N.powTwo n) ∣ x) : x=0 := by
  have pos (a : N.Element) (m : natHom N (N.powTwo a) ∣ natHom N a) : a=0 := by
    obtain ⟨z,ex⟩ := m
    obtain ⟨b,hb|hb⟩ := nat_or_neg N z
    · rw [hb,← map_mul] at ex
      have same := natHom_injective N ex
      by_contra ne
      have bne : b≠0 := fun eq => ne (by simpa [eq] using same)
      obtain ⟨t,rfl⟩ := N.predecessor bne
      obtain ⟨k,lb⟩ := N.powTwo_bound a
      let w := k + (a+1+k)*t
      have impossible : a=a+(w+1) := calc
        a = N.powTwo a*(t+1) := same
        _ = a+(w+1) := by rw [lb]; dsimp [w]; ring
      exact N.add_one_ne_zero w (add_left_cancel (impossible.symm.trans (add_zero _).symm))
    · rw [hb,mul_neg,← map_mul] at ex
      have eq := eq_neg_iff_add_eq_zero.1 ex
      rw [← map_add,← map_zero (natHom N)] at eq
      have zero := natHom_injective N eq
      by_contra ne
      obtain ⟨t,m⟩ := N.predecessor ne
      apply N.add_one_ne_zero (t + N.powTwo a * b)
      calc
        (t+N.powTwo a*b)+1 = (t+1)+N.powTwo a*b := by ac_rfl
        _ = 0 := m ▸ zero
  obtain ⟨a,xa|xa⟩ := nat_or_neg N x
  · rw [xa,pos a (xa ▸ divides a),map_zero]
  · have dv := (dvd_neg.1 (xa ▸ divides a) : natHom N (N.powTwo a) ∣ natHom N a)
    rw [xa,pos a dv,map_zero,neg_zero]

end
end Cotorsion.GBC.InternalInteger
