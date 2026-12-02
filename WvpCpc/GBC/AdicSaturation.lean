import WvpCpc.GBC.AdicVectors

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

abbrev Closed {I : M} (S : M) := InternalModule.Closed (h:=h) S (InternalInteger.fields N) (vectorFields N I)

private theorem divisibility_class (I : M) :
    {p | ∃ n, r n N.set ∧ r (h.bin (vectorFields N I 3) (powerValue N n) (h.second p)) (h.first p)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 1 := .exIn 4 (v 3) (.ex 5 (.conj (.pred 0 (.pair (v 4) (v 5))) (.mem (.app (.app (v 0) (v 5)) (v 1)) (v 2))))
  let a : Fin 4 → M → M := ![fun _ => vectorFields N I 3,h.second,h.first,fun _ => N.set]
  have c := h.formula_class φ (K:=fun _ => h.classGraph (powerValue N)) (fun _ => power_class N) a
    (fun i => by fin_cases i <;> first | exact h.classMap_const _ | exact h.classMap_first | exact h.classMap_second)
  have pv (x y : M) : h.opair x y ∈ h.classGraph (powerValue N) ↔ y=powerValue N x := (h.rel_iff _).symm.trans h.rel_classGraph
  simpa [φ,v,a,pv,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,Model.bin] using c

def saturation (I S : M) := h.classSection (divisibility_class N I) S (FreeModule.coefficients (coefficients N) I)

theorem mem_saturation {I S : M} (v : Vector N I) :
    r v.1 (saturation N I S) ↔ ∃ n : N.Element, r (scale N (integerHom N (power N n)) v).1 S := by
  rw [saturation,h.mem_classSection]
  simp only [v.2,true_and,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  constructor
  · rintro ⟨n,hn,m⟩
    let k : N.Element := ⟨n,hn⟩
    have e := (power_val N k).trans rfl
    exact ⟨k, vectorFields_smul N (power N k) v ▸ (e ▸ m)⟩
  · rintro ⟨n,m⟩
    exact ⟨n.1,n.2,(power_val N n).symm ▸ ((vectorFields_smul N (power N n) v).symm ▸ m)⟩

theorem subset_saturation {I S : M} (cl : Closed N (I:=I) S) : SubsetOf r S (saturation N I S) := by
  intro x hx
  let v : Vector N I := ⟨x,cl.subset _ hx⟩
  apply (mem_saturation N v).2
  exact ⟨0,by simpa only [power,N.powTwo_zero,map_one,scale_one] using hx⟩

theorem saturation_closed {I S : M} (cl : Closed N (I:=I) S) : Closed N (I:=I) (saturation N I S) := by
  have sub (x : M) (hx : r x (saturation N I S)) : r x (vectorFields N I 0) := ((h.mem_classSection _).1 hx).1
  have mul (a : Element N) (v : Vector N I) (hv : r v.1 S) : r (scale N (integerHom N a) v).1 S :=
    vectorFields_smul N a v ▸ cl.smul_mem a.1 a.2 v.1 hv
  refine ⟨sub,subset_saturation N cl _ cl.zero_mem,?_,?_⟩
  · intro x hx y hy
    let v : Vector N I := ⟨x,sub x hx⟩
    let w : Vector N I := ⟨y,sub y hy⟩
    obtain ⟨n,hn⟩ := (mem_saturation N v).1 hx
    obtain ⟨m,hm⟩ := (mem_saturation N w).1 hy
    refine (mem_saturation N (v+w)).2 ⟨n+m,?_⟩
    have eq (a b : N.Element) (z : Vector N I) : scale N (integerHom N (power N (a+b))) z =
        scale N (integerHom N (power N b)) (scale N (integerHom N (power N a)) z) := by
      rw [power_add,map_mul,scale_scale,_root_.mul_comm]
    rw [scale_add,eq n m v,add_comm n m,eq m n w]
    exact cl.add_mem _ (mul (power N m) _ hn) _ (mul (power N n) _ hm)
  · intro a ha x hx
    let v : Vector N I := ⟨x,sub x hx⟩
    let k : Element N := ⟨a,ha⟩
    obtain ⟨n,hn⟩ := (mem_saturation N v).1 hx
    change r (h.bin (vectorFields N I 3) k.1 v.1) (saturation N I S)
    rw [vectorFields_smul]
    refine (mem_saturation N _).2 ⟨n,?_⟩
    have e := mul k _ hn
    rw [scale_scale] at e ⊢
    rwa [_root_.mul_comm]

theorem saturation_pure {I S : M} (n : N.Element) (v : Vector N I)
    (hv : r (scale N (integerHom N (power N n)) v).1 (saturation N I S)) : r v.1 (saturation N I S) := by
  obtain ⟨m,hm⟩ := (mem_saturation N _).1 hv
  apply (mem_saturation N v).2
  exact ⟨m+n,by simpa only [scale_scale,power_add,map_mul] using hm⟩

end
end Cotorsion.GBC.InternalPadic
