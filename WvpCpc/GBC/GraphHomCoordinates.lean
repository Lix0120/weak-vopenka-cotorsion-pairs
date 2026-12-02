import WvpCpc.GBC.GraphArrowFamilies

namespace Cotorsion.GBC.InternalModule.GraphModuleFunctor
open Wilson FreeModule InternalInteger.HomFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
variable (E : GraphModuleFunctor h (InternalInteger.fields N))
local notation "K" => Coefficients.integer N
noncomputable section

theorem homCoefficients_of_unique {X Y : M} (gx : IsGraph r X) (gy : IsGraph r Y)
    (unique : ∀ f, Linear h (InternalInteger.carrier N) (E.obj X) (E.obj Y) f →
      ∃! v, r v (coefficients K (graphHoms h X Y)) ∧ combination N (graphHoms h X Y) (E.obj X) (E.obj Y) (E.arrowTable N X Y) v=f) :
    Nonempty (E.HomCoefficients N X Y) := by
  classical
  let J := graphHoms h X Y
  let V := coefficients K J
  let A := InternalModule.homs (h:=h) (InternalInteger.carrier N) (E.obj X) (E.obj Y)
  let act := combination N J (E.obj X) (E.obj Y) (E.arrowTable N X Y)
  let F := E.arrowTable_linear N gx gy
  have lin {v : M} (mv : r v V) := F.linear_combination (E.module _ gx) (E.module _ gy) mv
  obtain ⟨b,cb,eb⟩ := ModelOps.partial_inverse h (combination_class N J (E.obj X) (E.obj Y) (E.arrowTable N X Y)) V
  obtain ⟨_,e,ef,ev,_⟩ := cb.onSet h A
  have choose {f : M} (mf : r f A) : r (h.value e f) V ∧ act (h.value e f)=f := by
    obtain ⟨v,⟨mv,me⟩,_⟩ := unique f (InternalModule.mem_homs.1 mf)
    exact (ev f mf).symm ▸ eb f ⟨v,mv,me⟩
  have inv {v : M} (mv : r v V) : h.value e (act v)=v :=
    (unique (act v) (lin mv)).unique (choose (InternalModule.mem_homs.2 (lin mv))) ⟨mv,rfl⟩
  refine ⟨⟨A,V,e,fun _ => InternalModule.mem_homs,fun _ => mem_carrier N _ ,
    h.IsFunction_of_values ef (fun _ mf => (choose mf).1),
    fun v mv => ⟨act v,InternalModule.mem_homs.2 (lin mv),inv mv⟩,
    fun f mf g mg eq => (choose mf).2.symm.trans ((congrArg act eq).trans (choose mg).2),?_,?_⟩⟩
  · intro f mf g mg t mt sum j gj
    let v : Vector K J := ⟨_,(choose mf).1⟩
    let w : Vector K J := ⟨_,(choose mg).1⟩
    have same : act (v+w).1=t := by
      apply h.function_ext (lin (v+w).2).func (InternalModule.mem_homs.1 mt).func
      intro x mx
      exact (F.combination_add (E.module _ gy) v.2 w.2 mx).trans
        ((congrArg₂ (fun a b => h.bin (E.obj Y 2) (h.value a x) (h.value b x)) (choose mf).2 (choose mg).2).trans (sum _ mx).symm)
    have val : h.value e t=(v+w).1 := same ▸ inv (v+w).2
    exact (congrArg (fun s => h.value s j) val).trans (congrArg Subtype.val (coeff_add K v w ⟨j,(mem_graphHoms h).2 gj⟩))
  · intro f gf g gg
    have mf := (mem_graphHoms h).2 gf
    have eq : act (basis K J f)=E.map X Y f := (F.combination_basis (E.module _ gx) (E.module _ gy) mf).trans (E.arrowTable_value N gf)
    have val : h.value e (E.map X Y f)=basis K J f := eq ▸ inv (basis_mem K mf)
    have vz := (congrArg (fun t => h.value t g) val).trans (basis_val K ((mem_graphHoms h).2 gg))
    exact ⟨fun d => vz.trans (if_pos d),fun d => vz.trans (if_neg d)⟩

end
end Cotorsion.GBC.InternalModule.GraphModuleFunctor
