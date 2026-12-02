import WvpCpc.GBC.AdicCardinality
import WvpCpc.GBC.IntegerParity

namespace Cotorsion.GBC.InternalPadic
open Wilson InverseSystem.Material InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

private theorem le_plus (a b : N.Element) : r a.1 (a+b).1 ∨ a=a+b := by
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal a.2) (Model.ordinal_mem N.ordinal (a+b).2) with lt|eq|gt
  · exact Or.inl lt
  · exact Or.inr (Subtype.ext eq)
  · obtain ⟨k,e⟩ := N.gap gt
    have no : a=a+(b+k+1) := e.trans (by ac_rfl)
    exact (N.add_one_ne_zero (b+k) (add_left_cancel (no.symm.trans (add_zero _).symm))).elim

theorem power_ne_zero (k : N.Element) : power N k≠0 := fun e => N.powTwo_ne_zero k ((natHom_injective N) (e.trans (map_zero _).symm))

private theorem dvd_at_iff (x : Seq N) {k m : N.Element} (km : r k.1 m.1 ∨ k=m) :
    power N k ∣ atIndex N x k ↔ power N k ∣ atIndex N x m := by
  rcases km with lt|rfl
  · have d := coherent N x k m lt
    exact ⟨fun h => (show power N k ∣ atIndex N x m from by simpa only [sub_add_cancel] using dvd_add d h),fun h => by
      have v := dvd_sub h d
      simpa using v⟩
  · rfl

theorem order_exists (x : Seq N) (nz : quotient N x≠0) :
    ∃ k : N.Element, ∀ m : N.Element, (r (k+1).1 m.1 ∨ k+1=m) →
      ∃ u : Element N, atIndex N x m=power N k*u ∧ ¬ (2 : Element N) ∣ u := by
  let B := {t | r t N.set ∧ ¬ Congruent N t (zero N) (h.value x.1 t)}
  have cB : B ∈ classes := h.class_conj (h.classMap_id.membership h (h.classMap_const N.set))
    (h.class_neg (congruent_class N h.classMap_id (h.classMap_const (zero N)) ((h.classMap_const x.1).apply h h.classMap_id)))
  have mem (i : N.Element) : i.1 ∈ B ↔ ¬ power N i ∣ atIndex N x i := by
    have d := congruent_iff N i 0 (atIndex N x i)
    rw [sub_zero] at d
    exact (and_iff_right i.2).trans (not_congr d)
  have ne : ∃ t, t ∈ B := by
    by_contra! no
    exact nz ((quotient_zero_iff N _).2 (fun n => not_not.1 (fun e => no _ ((mem n).2 e))))
  obtain ⟨t,bad,least⟩ := h.class_foundation cB ne
  let n : N.Element := ⟨t,bad.1⟩
  have err : ¬ power N n ∣ atIndex N x n := (mem n).1 bad
  have nn : n≠0 := by
    rintro eq
    rw [eq] at err
    exact err (by simp [power])
  obtain ⟨k,ks⟩ := N.predecessor nn
  have kn : r k.1 n.1 := by rw [ks,N.succ_val]; exact (h.mem_successor _ _).2 (Or.inl rfl)
  have first : power N k ∣ atIndex N x k := not_not.1 (fun e => least _ kn ((mem k).2 e))
  refine ⟨k,fun m sm => ?_⟩
  have nm : r n.1 m.1 ∨ n=m := ks.symm ▸ sm
  have km : r k.1 m.1 := nm.elim (fun t => (Model.ordinal_mem N.ordinal m.2).1 _ t _ kn) (fun e => e ▸ kn)
  obtain ⟨u,v⟩ := (dvd_at_iff N x (Or.inl km)).1 first
  refine ⟨u,v,?_⟩
  rintro ⟨w,uw⟩
  apply err ((dvd_at_iff N x nm).2 ?_)
  refine ⟨w,?_⟩
  rw [ks,power_succ,v,uw]
  ring

instance : Nontrivial (Pad N) := (integerHom_injective N).nontrivial

instance : NoZeroDivisors (Pad N) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b e
    by_contra! nonzero
    obtain ⟨x,rfl⟩ := quotient_surj N a
    obtain ⟨y,rfl⟩ := quotient_surj N b
    obtain ⟨k,kval⟩ := order_exists N x nonzero.1
    obtain ⟨l,lval⟩ := order_exists N y nonzero.2
    let m := (k+l)+1
    have lk : r (k+1).1 m.1 ∨ k+1=m := by
      rw [show m=(k+1)+l by dsimp [m]; ac_rfl]
      exact le_plus N _ _
    have ll : r (l+1).1 m.1 ∨ l+1=m := by
      rw [show m=(l+1)+k by dsimp [m]; ac_rfl]
      exact le_plus N _ _
    obtain ⟨u,xu,nu⟩ := kval m lk
    obtain ⟨v,yv,nv⟩ := lval m ll
    obtain ⟨t,prod⟩ := (quotient_mul_zero_iff N x y).1 e m
    have cp : power N m=power N k*power N l*2 := by
      rw [show m=k+l+1 from rfl,power_succ]
      simp only [power,N.powTwo_plus,map_mul]
      ring
    rw [cp,xu,yv] at prod
    have cancel : (power N k*power N l)*(u*v)=(power N k*power N l)*(2*t) := by
      calc
        _ = (power N k*u)*(power N l*v) := by ring
        _ = _ := prod.trans (by ring)
    exact odd_mul N nu nv ⟨t,mul_left_cancel₀ (mul_ne_zero (power_ne_zero N k) (power_ne_zero N l)) cancel⟩

/-- The ring of the model's 2-adic integers is an integral domain. -/
theorem integral_domain : IsDomain (Pad N) := NoZeroDivisors.to_isDomain _

end
end Cotorsion.GBC.InternalPadic
