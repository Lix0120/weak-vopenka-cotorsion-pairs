import WvpCpc.GBC.AdicDivisors

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem parity (n : N.Element) : ∃ k : N.Element, n=k+k ∨ n=k+k+1 := by
  let d := N.plus_class h.classMap_id h.classMap_id
  let s := d.comp h h.classMap_successor
  let P := h.unionPair (h.classImage d N.set) (h.classImage s N.set)
  have m (a : N.Element) : r a.1 P ↔ ∃ k : N.Element, a=k+k ∨ a=k+k+1 := by
    simp only [P,h.mem_unionPair]
    constructor
    · rintro (e|o)
      · obtain ⟨k,hk,k2⟩ := (h.mem_classImage d _ _).1 e
        exact ⟨⟨k,hk⟩,Or.inl (Subtype.ext k2.symm)⟩
      · obtain ⟨k,hk,k2⟩ := (h.mem_classImage s _ _).1 o
        let k' : N.Element := ⟨k,hk⟩
        exact ⟨k',Or.inr (Subtype.ext (k2.symm.trans (N.succ_val (k'+k')).symm))⟩
    · rintro ⟨k,e|e⟩
      · exact Or.inl ((h.mem_classImage d _ _).2 ⟨_,k.2,congrArg Subtype.val e.symm⟩)
      · exact Or.inr ((h.mem_classImage s _ _).2 ⟨_,k.2,(N.succ_val (k+k)).symm.trans (congrArg Subtype.val e.symm)⟩)
  apply (m n).1
  apply N.induction_class (h.classMap_id.membership h (h.classMap_const P)) ((m 0).2 ⟨0,Or.inl (zero_add _).symm⟩) _ _ n.2
  intro t ht ih
  let a : N.Element := ⟨t,ht⟩
  obtain ⟨k,e|e⟩ := (m a).1 ih
  · exact N.succ_val a ▸ (m (a+1)).2 ⟨k,Or.inr (congrArg (· + 1) e)⟩
  · exact N.succ_val a ▸ (m (a+1)).2 ⟨k+1,Or.inl (by rw [e]; ring)⟩

end
end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.InternalInteger
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

instance : NoZeroDivisors (Element N) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b e
    obtain ⟨x,ax|ax⟩ := nat_or_neg N a <;> obtain ⟨y,by'|by'⟩ := nat_or_neg N b <;> rw [ax,by'] at e ⊢ <;>
      simp only [neg_mul,mul_neg,neg_neg,neg_eq_zero,← map_mul] at e ⊢ <;>
      exact (N.zero_of_mul_eq_zero (natHom_injective N (e.trans (map_zero _).symm))).imp (fun z => by simp [z]) (fun z => by simp [z])

theorem parity (x : Element N) : ∃ k : Element N, x=2*k ∨ x=2*k+1 := by
  obtain ⟨a,xa|xa⟩ := nat_or_neg N x <;> obtain ⟨k,ak|ak⟩ := N.parity a <;> rw [xa,ak] <;> simp only [map_add,map_one]
  · exact ⟨_,Or.inl (two_mul _).symm⟩
  · exact ⟨_,Or.inr (congrArg (· + 1) (two_mul _).symm)⟩
  · exact ⟨-natHom N k,Or.inl (by ring)⟩
  · exact ⟨-(natHom N k)-1,Or.inr (by ring)⟩

theorem not_two_dvd_one : ¬ (2 : Element N) ∣ 1 := by
  have bad := InternalPadic.power_succ_not_dvd N 0
  have one : InternalPadic.power N 0=(1 : Element N) := by simp [InternalPadic.power]
  rwa [InternalPadic.power_succ,one,one_add_one_eq_two] at bad

theorem not_two_dvd_odd (z : Element N) : ¬ (2 : Element N) ∣ 2*z+1 := by
  intro h
  have w := dvd_sub h (dvd_mul_right 2 z)
  apply not_two_dvd_one N
  simpa only [add_sub_cancel_left] using w

theorem odd_mul {x y : Element N} (hx : ¬(2 : Element N) ∣ x) (hy : ¬(2 : Element N) ∣ y) : ¬(2 : Element N) ∣ x*y := by
  obtain ⟨s,p|p⟩ := parity N x
  · exact (hx ⟨_,p⟩).elim
  obtain ⟨t,q|q⟩ := parity N y
  · exact (hy ⟨_,q⟩).elim
  rw [p,q,show (2*s+1)*(2*t+1)=2*(2*s*t+s+t)+1 by ring]
  exact not_two_dvd_odd N _

end
end Cotorsion.GBC.InternalInteger
