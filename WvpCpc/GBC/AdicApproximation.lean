import WvpCpc.GBC.AdicDomain

namespace Cotorsion.GBC.Wilson.NaturalNumbers
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem lt_add_succ (a b : N.Element) : r a.1 (a+(b+1)).1 := by
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal a.2) (Model.ordinal_mem N.ordinal (a+(b+1)).2) with lt|same|back
  · exact lt
  · have no : a=a+(b+1) := Subtype.ext same
    exact (N.add_one_ne_zero b (add_left_cancel (no.symm.trans (add_zero _).symm))).elim
  · obtain ⟨k,e⟩ := N.gap back
    let t := b+1+k
    have no : a=a+(t+1) := e.trans (by dsimp [t]; ac_rfl)
    exact (N.add_one_ne_zero t (add_left_cancel (no.symm.trans (add_zero _).symm))).elim

theorem le_add (a b : N.Element) : r a.1 (a+b).1 ∨ a=a+b := by
  by_cases z : b=0
  · exact Or.inr (by rw [z,add_zero])
  obtain ⟨k,rfl⟩ := N.predecessor z
  exact Or.inl (N.lt_add_succ a k)

theorem plus_lt {a b : N.Element} (lt : r a.1 b.1) (k : N.Element) : r (a+k).1 (b+k).1 := by
  obtain ⟨c,e⟩ := N.gap lt
  rw [show b+k=(a+k)+(c+1) by rw [e]; ac_rfl]
  exact N.lt_add_succ _ _

end
end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.InternalPadic
open Wilson InverseSystem.Material InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem power_add (a b : N.Element) : power N (a+b)=power N a*power N b := by simp only [power,N.powTwo_plus,map_mul]

private theorem division_sequence (x : Seq N) (n : N.Element) (a : Element N) (atn : power N n ∣ atIndex N x n-a) :
    ∃ y : Seq N, ∀ k, atIndex N x (k+n)=a+power N n*atIndex N y k := by
  let pred := fun p : M => r (h.second p) (carrier N) ∧
    h.value x.1 (N.plus (h.first p) n.1)=h.bin (add N) a.1 (h.bin (mul N) (power N n).1 (h.second p))
  have c : {p | pred p} ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    (((h.classMap_const x.1).apply h (N.plus_class h.classMap_first (h.classMap_const n.1))).equalizer h
      (((h.classMap_const _).apply h (h.classMap_const _)).apply h
        (((h.classMap_const _).apply h (h.classMap_const _)).apply h h.classMap_second)))
  obtain ⟨q,cq,pick⟩ := h.choiceMap c
  have rel (k : N.Element) (v : M) : Rel r {p | pred p} k.1 v ↔ r v (carrier N) ∧
      (atIndex N x (k+n)).1=h.bin (add N) a.1 (h.bin (mul N) (power N n).1 v) := by simp only [h.rel_iff,Set.mem_setOf_eq,pred,h.first_pair,h.second_pair]; rfl
  have p (k : N.Element) : r (q k.1) (carrier N) ∧ (atIndex N x (k+n)).1=h.bin (add N) a.1 (h.bin (mul N) (power N n).1 (q k.1)) := by
    have le : r n.1 (k+n).1 ∨ n=k+n := by rw [add_comm k n]; exact N.le_add _ _
    have diff : power N n ∣ atIndex N x (k+n)-atIndex N x n := le.elim (coherent N x n _) (fun e => by rw [← e]; simp)
    obtain ⟨u,eq⟩ : power N n ∣ atIndex N x (k+n)-a := by simpa only [sub_add_sub_cancel] using dvd_add diff atn
    have ep : atIndex N x (k+n)=a+power N n*u := (sub_eq_iff_eq_add.1 eq).trans (add_comm _ _)
    exact (rel _ _).1 (pick _ ⟨u.1,(rel _ _).2 ⟨u.2,congrArg Subtype.val ep⟩⟩)
  obtain ⟨_,f,ff,ev,_⟩ := cq.onSet h N.set
  have fn : IsFunction r N.set (carrier N) f := h.IsFunction_of_values ff (fun k hk => ev k hk ▸ (p (⟨k,hk⟩ : N.Element)).1)
  let term (k : N.Element) : Element N := ⟨_,h.value_mem fn k.2⟩
  have val (k : N.Element) : atIndex N x (k+n)=a+power N n*term k := Subtype.ext <|
    (p k).2.trans (congrArg (fun z => h.bin (add N) a.1 (h.bin (mul N) (power N n).1 z)) (ev k.1 k.2).symm)
  refine ⟨⟨f,(mem_sequences N).2 ⟨fn,?_⟩⟩,val⟩
  intro i hi j hj lt
  let k : N.Element := ⟨i,hi⟩
  let m : N.Element := ⟨j,hj⟩
  apply (congruent_iff N k (term k) (term m)).2
  obtain ⟨u,e⟩ := coherent N x (k+n) (m+n) (N.plus_lt (a:=k) (b:=m) lt n)
  rw [val m,val k,power_add] at e
  refine ⟨u,mul_left_cancel₀ (power_ne_zero N n) ?_⟩
  calc
    _ = (a+power N n*term m)-(a+power N n*term k) := by ring
    _ = _ := e.trans (by ring)

theorem quotient_linear_iff (x : Seq N) (n : N.Element) (a : Element N) :
    (∃ y : Pad N, quotient N x=integerHom N a+integerHom N (power N n)*y) ↔ power N n ∣ atIndex N x n-a := by
  constructor
  · rintro ⟨z,e⟩
    obtain ⟨y,rfl⟩ := quotient_surj N z
    have d := (linear_eq_iff N x y a _).1 e n
    have t := dvd_sub (dvd_mul_right (power N n) (atIndex N y n)) d
    convert t using 1
    ring
  · intro m
    obtain ⟨y,ev⟩ := division_sequence N x n a m
    refine ⟨quotient N y,(linear_eq_iff N x y a _).2 (fun k => ?_)⟩
    rw [← ev]
    exact (N.le_add k n).elim (coherent N x k _) (fun e => by rw [← e]; simp)

/-- Integer approximations modulo every internal power of two. -/
theorem approximation (z : Pad N) (n : N.Element) : ∃ a : Element N, integerHom N (power N n) ∣ z-integerHom N a := by
  obtain ⟨x,rfl⟩ := quotient_surj N z
  obtain ⟨q,e⟩ := (quotient_linear_iff N x n (atIndex N x n)).2 (by simp)
  exact ⟨_,q,sub_eq_iff_eq_add.2 (e.trans (add_comm _ _))⟩

theorem separated (z : Pad N) (m : ∀ n : N.Element, integerHom N (power N n) ∣ z) : z=0 := by
  obtain ⟨x,rfl⟩ := quotient_surj N z
  apply (quotient_zero_iff N _).2
  intro n
  obtain ⟨y,e⟩ := m n
  have v := (quotient_linear_iff N x n 0).1 ⟨y,by simpa using e⟩
  simpa using v

end
end Cotorsion.GBC.InternalPadic
