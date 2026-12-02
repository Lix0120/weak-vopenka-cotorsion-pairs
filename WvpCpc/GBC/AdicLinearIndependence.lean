import WvpCpc.GBC.AdicEvaluation
import WvpCpc.GBC.FiniteOrdinalMaximum
import WvpCpc.GBC.FreeModuleSupport

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

structure IndependentFamily (θ w : M) : Prop where
  ord : OrdinalIn r θ
  func : IsFunction r θ (completion N) w
  avoids : ∀ i, r i θ → AvoidsQuadratics N (adjoin N (h.range (h.restrict w i))) (h.value w i)

variable {N} {θ w : M}
namespace IndependentFamily
variable (W : IndependentFamily N θ w)
abbrev Point := FreeModule.Point (r:=r) θ

def value (i : Point (r:=r) (θ:=θ)) : Pad N := ⟨h.value w i.1,h.value_mem W.func i.2⟩

def previous (i : Point (r:=r) (θ:=θ)) := h.range (h.restrict w i.1)
include W in
theorem previous_subset (i : Point (r:=r) (θ:=θ)) : SubsetOf r (previous (h:=h) (w:=w) i) (completion N) := by
  have F : IsFunction r i.1 (completion N) (h.restrict w i.1) := h.restrict_function (fun j hj => h.value_mem W.func (W.ord.1 _ i.2 _ hj))
  intro x hx
  obtain ⟨j,hj,rfl⟩ := (FreeModule.word_range F).1 hx
  exact h.value_mem F hj

theorem value_mem_previous {i j : Point (r:=r) (θ:=θ)} (lt : r j.1 i.1) :
    r (W.value j).1 (adjoin N (previous (h:=h) (w:=w) i)) := by
  have F : IsFunction r i.1 (completion N) (h.restrict w i.1) := h.restrict_function (fun k hk => h.value_mem W.func (W.ord.1 _ i.2 _ hk))
  exact subset_adjoin N (W.previous_subset i) _ ((FreeModule.word_range F).2 ⟨_,lt,h.restrict_value w lt⟩)

theorem quadratic (i : Point (r:=r) (θ:=θ)) {a b c : Pad N}
    (am : r a.1 (adjoin N (previous (h:=h) (w:=w) i))) (bm : r b.1 (adjoin N (previous (h:=h) (w:=w) i)))
    (cm : r c.1 (adjoin N (previous (h:=h) (w:=w) i))) (eqn : a*W.value i*W.value i+b*W.value i+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have eq := (quadraticValue_eq N a b c (W.value i)).trans (congrArg Subtype.val eqn)
  obtain ⟨ea,eb,ec⟩ := W.avoids _ i.2 _ am _ bm _ cm eq
  exact ⟨Subtype.ext ea,Subtype.ext eb,Subtype.ext ec⟩

abbrev Z := Coefficients.integer N
abbrev coeff (v : IntegralVector N θ) (i : Point (r:=r) (θ:=θ)) := FreeModule.coeff (Z (N:=N)) v i

include W in
theorem exists_max_support (u v : IntegralVector N θ) (nz : ∃ i, coeff u i ≠ 0 ∨ coeff v i ≠ 0) :
    ∃ i, (coeff u i ≠ 0 ∨ coeff v i ≠ 0) ∧ ∀ j, (coeff u j ≠ 0 ∨ coeff v j ≠ 0) → r j.1 i.1 ∨ j=i := by
  let k := Coefficients.integer N
  let S := h.unionPair (FreeModule.support k θ u.1) (FreeModule.support k θ v.1)
  have m (x : M) : r x S ↔ ∃ i : Point (r:=r) (θ:=θ), x=i.1 ∧ (coeff u i ≠ 0 ∨ coeff v i ≠ 0) := by
    constructor
    · intro hx
      rcases h.mem_unionPair.1 hx with hu|hv
      · obtain ⟨xi,ne⟩ := (FreeModule.mem_support k).1 hu
        exact ⟨⟨x,xi⟩,rfl,Or.inl (fun e => ne (congrArg Subtype.val e))⟩
      · obtain ⟨xi,ne⟩ := (FreeModule.mem_support k).1 hv
        exact ⟨⟨x,xi⟩,rfl,Or.inr (fun e => ne (congrArg Subtype.val e))⟩
    · rintro ⟨i,rfl,hu|hv⟩
      · exact h.mem_unionPair.2 (Or.inl ((FreeModule.mem_support k).2 ⟨i.2,fun e => hu (Subtype.ext e)⟩))
      · exact h.mem_unionPair.2 (Or.inr ((FreeModule.mem_support k).2 ⟨i.2,fun e => hv (Subtype.ext e)⟩))
  obtain ⟨b,hb,cover⟩ := FreeModule.common_support N (InternalInteger.fields N) u.2 v.2
  have sub (x : M) (hx : r x S) : r x (h.range b) := by
    obtain ⟨i,rfl,ne⟩ := (m x).1 hx
    exact cover _ i.2 (ne.imp (fun h => fun e => h (Subtype.ext e)) (fun h => fun e => h (Subtype.ext e)))
  obtain ⟨i,ni⟩ := nz
  have is := (m _).2 ⟨i,rfl,ni⟩
  obtain ⟨x,xs,_,bound⟩ := N.exists_max_of_word hb (A:=S) (fun a ha => by obtain ⟨j,rfl,_⟩ := (m a).1 ha; exact Model.ordinal_mem W.ord j.2)
    ⟨i.1,is,sub i.1 is⟩
  obtain ⟨k,rfl,kn⟩ := (m x).1 xs
  refine ⟨k,kn,fun j hj => ?_⟩
  have js := (m _).2 ⟨j,rfl,hj⟩
  exact (bound j.1 js (sub j.1 js)).imp_right Subtype.ext

def remove (v : IntegralVector N θ) (i : Point (r:=r) (θ:=θ)) := v-coeff v i • FreeModule.basisVector (Z (N:=N)) i

open Classical in
theorem remove_coeff (v : IntegralVector N θ) (i j : Point (r:=r) (θ:=θ)) :
    coeff (remove v i) j = if i=j then 0 else coeff v j := by
  classical
  change FreeModule.coeff _ (v + -(coeff v i • FreeModule.basisVector _ i)) j=_
  rw [FreeModule.coeff_add,FreeModule.coeff_neg,FreeModule.coeff_smul,FreeModule.coeff_basis]
  by_cases eq : i=j
  · subst j; simp
  · simp [eq]

theorem evaluate_split (v : IntegralVector N θ) (i : Point (r:=r) (θ:=θ)) :
    evaluate N W.func v = evaluate N W.func (remove v i)+integerHom N (coefficientInteger N (coeff v i))*W.value i := by
  have e : remove v i+coeff v i • FreeModule.basisVector (Z (N:=N)) i=v := sub_add_cancel _ _
  have val : evaluate N W.func (FreeModule.basisVector (Z (N:=N)) i)=W.value i := Subtype.ext (evaluate_basis N W.func i)
  calc
    _ = evaluate N W.func (remove v i+coeff v i • FreeModule.basisVector (Z (N:=N)) i) := congrArg _ e.symm
    _ = _ := by rw [evaluate_add,evaluate_smul,val]

theorem removed_previous (v : IntegralVector N θ) (i : Point (r:=r) (θ:=θ)) (bound : ∀ j, coeff v j ≠ 0 → r j.1 i.1 ∨ j=i) :
    r (evaluate N W.func (remove v i)).1 (adjoin N (previous (h:=h) (w:=w) i)) := by
  apply evaluate_mem_adjoin N W.func (W.previous_subset i)
  intro j ne
  change coeff (remove v i) j ≠ 0 at ne
  rw [remove_coeff] at ne
  split at ne
  · contradiction
  · rename_i diff
    exact W.value_mem_previous ((bound j ne).resolve_right (Ne.symm diff))

theorem evaluate_eq_integer {v : IntegralVector N θ} {a : Element N} (eq : evaluate N W.func v=integerHom N a) : v=0 ∧ a=0 := by
  classical
  suffices z : v=0 by
    rw [z,evaluate_zero] at eq
    exact ⟨z,integerHom_injective N (eq.symm.trans (map_zero _).symm)⟩
  by_contra nz
  have ne : ∃ i, coeff v i ≠ 0 := by
    by_contra! all
    apply nz
    exact FreeModule.ext _ _ _ (fun i => (all i).trans (FreeModule.coeff_zero _ i).symm)
  obtain ⟨i,ni,bound⟩ := W.exists_max_support v v (ne.imp (fun _ he => Or.inl he))
  let A := previous (h:=h) (w:=w) i
  have sub := W.previous_subset i
  let y := evaluate N W.func (remove v i)
  have ym : r y.1 (adjoin N A) := W.removed_previous v i (fun j jn => bound j (Or.inl jn))
  let c := coefficientInteger N (coeff v i)
  have e := W.evaluate_split v i
  have er : (0 : Pad N)*W.value i*W.value i+integerHom N c*W.value i+(y+integerHom N (-a))=0 := by
    rw [map_neg]; change 0*_*_+_*_+(evaluate N W.func (remove v i)+ -integerHom N a)=0
    linear_combination eq-e
  have z : r (0 : Pad N).1 (adjoin N A) := by simpa only [map_zero] using integer_mem_adjoin N sub 0
  have cz := (W.quadratic i z (integer_mem_adjoin N sub c) (add_mul_mem_adjoin N sub ym (integer_mem_adjoin N sub (-a))).1 er).2.1
  exact ni.elim id id (Subtype.ext (congrArg Subtype.val (integerHom_injective N (cz.trans (map_zero _).symm))))

end IndependentFamily
end
end Cotorsion.GBC.InternalPadic
