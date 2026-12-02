import WvpCpc.GBC.AdicCompletion

namespace Cotorsion.GBC.Wilson.NaturalNumbers
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem zero_of_add_eq_zero {a b : N.Element} (e : a+b=0) : a=0 := by
  by_contra nz
  obtain ⟨t,rfl⟩ := N.predecessor nz
  exact N.add_one_ne_zero (t+b) ((show (t+b)+1=(t+1)+b by ac_rfl).trans e)

theorem zero_of_mul_eq_zero {a b : N.Element} (e : a*b=0) : a=0 ∨ b=0 := by
  by_contra! nz
  obtain ⟨k,rfl⟩ := N.predecessor nz.1
  obtain ⟨l,rfl⟩ := N.predecessor nz.2
  exact N.add_one_ne_zero (k*l+k+l) ((show (k*l+k+l)+1=(k+1)*(l+1) by ring).trans e)

theorem mul_left_injective {p : N.Element} (nz : p≠0) : Function.Injective (fun a : N.Element => p*a) := by
  have ne {a b : N.Element} (e : r a.1 b.1) : p*a≠p*b := by
    obtain ⟨k,eq⟩ := N.gap e
    intro same
    have ab : p*a=p*a+p*(k+1) := same.trans (by rw [eq]; ring)
    have z : p*(k+1)=0 := add_left_cancel (ab.symm.trans (add_zero _).symm)
    exact (N.zero_of_mul_eq_zero z).elim nz (N.add_one_ne_zero k)
  intro a b m
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal a.2) (Model.ordinal_mem N.ordinal b.2) with ab|e|ba
  · exact (ne ab m).elim
  · exact Subtype.ext e
  · exact (ne ba m.symm).elim

theorem powTwo_ne_zero (n : N.Element) : N.powTwo n≠0 := by
  obtain ⟨k,e⟩ := N.powTwo_bound n
  exact fun z => N.add_one_ne_zero (n+k) ((show (n+k)+1=(n+1)+k by ac_rfl).trans (e.symm.trans z))

theorem powTwo_plus (a b : N.Element) : N.powTwo (a+b)=N.powTwo a*N.powTwo b := by
  let L := fun x : M => h.value N.powers (N.plus x b.1)
  let R := fun x : M => N.times (h.value N.powers x) (h.value N.powers b.1)
  have F := (h.classMap_const N.powers).apply h h.classMap_id
  have cL : h.ClassMap L := (h.classMap_const N.powers).apply h (N.plus_class h.classMap_id (h.classMap_const b.1))
  have cR : h.ClassMap R := N.times_class F (h.classMap_const _)
  have zero : N.powTwo ((0 : N.Element)+b)=N.powTwo 0*N.powTwo b := by simp
  apply Subtype.ext
  apply N.induction_eq cL cR (congrArg Subtype.val zero) _ a.1 a.2
  intro k hk ih
  let x : N.Element := ⟨k,hk⟩
  have p : N.powTwo (x+b)=N.powTwo x*N.powTwo b := Subtype.ext ih
  have s : N.powTwo ((x+1)+b)=N.powTwo (x+1)*N.powTwo b := by
    rw [show (x+1)+b=(x+b)+1 by ac_rfl,N.powTwo_succ,N.powTwo_succ,p,add_mul]
  exact (N.succ_val x) ▸ congrArg Subtype.val s

end
end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem power_succ (a : N.Element) : power N (a+1)=power N a+power N a := by
  unfold power
  rw [N.powTwo_succ,map_add]

theorem power_dvd {a b : N.Element} (ab : r a.1 b.1) : power N a ∣ power N b := by
  obtain ⟨k,e⟩ := N.gap ab
  rw [show b=a+(k+1) by rw [e,add_assoc]]
  exact ⟨power N (k+1),by unfold power; rw [N.powTwo_plus,map_mul]⟩

theorem power_succ_not_dvd (a : N.Element) : ¬ power N (a+1) ∣ power N a := by
  rintro ⟨z,eq⟩
  obtain ⟨b,bp|bn⟩ := nat_or_neg N z
  · rw [power,bp,power,← map_mul] at eq
    have e := natHom_injective N eq
    rw [N.powTwo_succ,add_mul,← mul_add] at e
    have odd : (1 : N.Element)=b+b := N.mul_left_injective (N.powTwo_ne_zero a) ((mul_one _).trans e)
    by_cases bz : b=0
    · rw [bz,zero_add] at odd
      exact N.add_one_ne_zero 0 ((zero_add (1 : N.Element)).trans odd)
    · obtain ⟨t,rfl⟩ := N.predecessor bz
      have n : 1=1+((t+t)+1) := odd.trans (by ac_rfl)
      exact N.add_one_ne_zero (t+t) (add_left_cancel (n.symm.trans (add_zero _).symm))
  · rw [bn,mul_neg,power,power,← map_mul] at eq
    have e := eq_neg_iff_add_eq_zero.1 eq
    rw [← map_add,← map_zero (natHom N)] at e
    exact N.powTwo_ne_zero a (N.zero_of_add_eq_zero (natHom_injective N e))

end
end Cotorsion.GBC.InternalPadic
