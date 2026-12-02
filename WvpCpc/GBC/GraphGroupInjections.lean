import WvpCpc.GBC.GraphGroupAlmostFull
import WvpCpc.GBC.GraphPostcomposition

namespace Cotorsion.GBC.BoundedGraph.GroupRepresentation
open Wilson InternalModule InternalPadic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h} (P : GroupRepresentation N)
variable {X Y k : M}
noncomputable section

abbrev V := InternalPadic.Vector N (Basis.basis h N.set)

def vector {x : M} (hx : r x P.D.group) : V (N:=N) := ⟨x,P.D.group_closed.subset x hx⟩

theorem extend_left (a : A (N:=N)) :
    ∃ T : FreeModule.Map (coefficients N) (Basis.basis h N.set) (Basis.basis h N.set),
      FreeModule.Coded (coefficients N) T ∧ (∀ z : A (N:=N), T (integral N z)=integral N ((graphAlgebra N).B.op a z)) ∧
      ∀ z : V (N:=N), r z.1 P.D.group → h.value (P.act a) z.1=(T z).1 := by
  let B := (graphAlgebra N).B
  obtain ⟨T,ct,ag⟩ := extend_scalars (B.right a)
  obtain ⟨f,F,eg⟩ := P.D.restrict_commuting (B.op a) T ct ag (fun x y=>by rw [P.product]; exact ((graphAlgebra N).assoc a x y).symm)
  have eq := P.D.end_ext (P.act_end a) F (fun x=> (P.ring.eval_integral a x).trans (by
    rw [P.product]
    exact (congrArg Subtype.val (ag x)).symm.trans (eg _ (P.D.integral_mem x)).symm))
  exact ⟨T,ct,ag,fun x hx=>eq ▸ eg x hx⟩

theorem post_inverse (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (hk : IsGraphHom r X Y k)
    (ki : Injection h (h.first X) (h.first Y) k) :
    ∃ L : FreeModule.Map (Coefficients.integer N) (Basis.basis h N.set) (Basis.basis h N.set),
    ∃ T : FreeModule.Map (coefficients N) (Basis.basis h N.set) (Basis.basis h N.set),
      (∀ z : A (N:=N), T (integral N z)=integral N (L z)) ∧
      ∀ z : M, r z (P.space X) → ∀ v : V (N:=N), v.1=h.value (P.endo (tag h X Y k)) z → (T v).1=z := by
  let d := generator (Coefficients.integer N) N.set (tag h X Y k) ((tag_mem h).2 ⟨hx,hy,hk⟩)
  obtain ⟨L,cL,back⟩ := post_retraction N hx hy hk ki
  obtain ⟨T,ct,at'⟩ := extend_scalars cL
  obtain ⟨K,ck,ak,ev⟩ := P.extend_left d
  obtain ⟨E,ce,ae,ep⟩ := P.extend_left (idem hx)
  have retr : T.comp K=E := (ct.comp _ ck).ext _ ce (fun i => by
    let q := FreeModule.basisVector (Coefficients.integer N) i
    have b : integral N q=FreeModule.basisVector (coefficients N) i := integral_basis N i
    change T (K (FreeModule.basisVector (coefficients N) i))=E _
    rw [← b,ak,at',ae,back q])
  refine ⟨L,T,at',fun z mz v eq=>?_⟩
  let Z := P.vector ((P.space_closed hx).subset z mz)
  have kZ := ev Z ((P.space_closed hx).subset z mz)
  have eZ := ep Z ((P.space_closed hx).subset z mz)
  have vv : v=K Z := Subtype.ext (eq.trans kZ)
  have e := LinearMap.congr_fun retr Z
  change T (K Z)=E Z at e
  exact (congrArg (fun t=>(T t).1) vv).trans ((congrArg Subtype.val e).trans (eZ.symm.trans (P.fixes hx mz)))

theorem preservesInjections : P.functor.PreservesInjections := by
  intro X Y k hx hy hk ki
  obtain ⟨_,T,_,back⟩ := P.post_inverse hx hy hk ki
  refine ⟨(P.map_linear hx hy hk).func,fun z hz t ht e => ?_⟩
  let v := h.value (P.endo (tag h X Y k)) z
  have vm : r v P.D.group := h.value_mem (P.endo_linear ((tag_mem h).2 ⟨hx,hy,hk⟩)).func ((P.space_closed hx).subset z hz)
  have vt : v=h.value (P.endo (tag h X Y k)) t := (P.mapCode_val hz).symm.trans (e.trans (P.mapCode_val ht))
  exact (back z hz (P.vector vm) rfl).symm.trans (back t ht (P.vector vm) vt)

end
end Cotorsion.GBC.BoundedGraph.GroupRepresentation
