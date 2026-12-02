import WvpCpc.GBC.CoherentEndRankOne
import WvpCpc.GBC.CoherentEndClasses

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G X Y : Fields M}

theorem phi_code_class (R : RingFields M) (G : Fields M) {K : M → Fields M}
    (ck : h.ClassMap (fun i => code h (K i))) : h.ClassMap (fun i => code h (phi (h:=h) R G (K i))) := by
  have rows (i : Fin 4) : h.ClassMap (fun p => K p i) := by
    fin_cases i
    · simpa only [code,h.first_pair,Function.comp_def] using (ck.comp h h.classMap_first).comp h h.classMap_first
    · simpa only [code,h.first_pair,h.second_pair,Function.comp_def] using (ck.comp h h.classMap_first).comp h h.classMap_second
    · simpa only [code,h.first_pair,h.second_pair,Function.comp_def] using (ck.comp h h.classMap_second).comp h h.classMap_first
    · simpa only [code,h.second_pair,Function.comp_def] using (ck.comp h h.classMap_second).comp h h.classMap_second
  have c := phi_class (G:=fun _ => G) R (fun i => h.classMap_const (G i)) rows
  exact ((c 0).pair h (c 1)).pair h ((c 2).pair h (c 3))

namespace FreeSummand
variable (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
include D A rr

/-- Full faithfulness of Hom(G,−) when R is a summand of G. -/
theorem post_fullyFaithful (B : RightModule h R X) (C : RightModule h R Y) {p : M}
    (P : Linear h (ring (h:=h) R G 0) (phi (h:=h) R G X) (phi (h:=h) R G Y) p) :
    ∃! f, Linear h (R 0) X Y f ∧ post (h:=h) R G X f=p := by
  let ψ (x : M) := h.value (h.value p (D.fromElement X x)) D.vector
  have cψ : h.ClassMap ψ := ((h.classMap_const p).apply h (D.from_class X)).apply h (h.classMap_const D.vector)
  have vmem := D.vector_mem rr
  have pf {g : M} (L : Linear h (R 0) G X g) := mem_homs.1 (h.value_mem P.func (mem_homs.2 L))
  have point {g v : M} (L : Linear h (R 0) G X g) (mv : r v (G 0)) :
      ψ (h.value g v)=h.value (h.value p g) v := by
    let a := D.fromElement G v
    have T := D.from_linear A rr A mv
    have ma := mem_homs.2 T
    have mg := mem_homs.2 L
    have eqn : h.value p (D.fromElement X (h.value g v))=h.compose a (h.value p g) :=
      (congrArg (h.value p) ((action_eq ma mg).trans (D.compose_from A rr B L mv)).symm).trans
        ((P.map_smul _ ma _ mg).trans (action_eq ma (h.value_mem P.func mg)))
    exact (congrArg (h.value · D.vector) eqn).trans ((h.compose_value T.func vmem).trans
      (congrArg (h.value (h.value p g)) (D.from_at_vector rr A mv)))
  obtain ⟨_,f,ft,ev,_⟩ := cψ.onSet h (X 0)
  have L : Linear h (R 0) X Y f := by
    refine ⟨h.IsFunction_of_values ft (fun x mx => (ev x mx).symm ▸ h.value_mem (pf (D.from_linear A rr B mx)).func vmem),?_,?_⟩
    · intro x mx y my
      rw [ev _ (h.bin_mem B.add_func mx my),ev x mx,ev y my]
      have m (z : M) (mz : r z (X 0)) := mem_homs.2 (D.from_linear A rr B mz)
      have add := (congrArg (h.value p) (D.from_add A rr B mx my)).trans (P.map_add _ (m x mx) _ (m y my))
      exact (congrArg (h.value · D.vector) add).trans ((congrArg (h.value · D.vector)
        (addition_eq (h.value_mem P.func (m x mx)) (h.value_mem P.func (m y my)))).trans (sumMap_value (Y 2) vmem))
    · intro s ms x mx
      rw [ev _ (h.bin_mem B.smul_func ms mx),ev x mx]
      have F := D.from_linear A rr B mx
      have inc := h.value_mem D.incl_linear.func ms
      have val : h.value (D.fromElement X x) (h.value D.incl s)=h.bin (X 3) s x :=
        (D.from_value inc).trans (congrArg (fun t => h.bin (X 3) t x) (D.proj_incl ms))
      exact (congrArg ψ val.symm).trans ((point F inc).trans
        ((congrArg (h.value (h.value p (D.fromElement X x))) (rightRegular_hom_value h rr D.incl_linear ms)).trans
           ((pf F).map_smul s ms D.vector vmem)))
  have post_eq : post (h:=h) R G X f=p := by
    apply h.function_ext (post_linear A B C L).func P.func
    intro g mg
    have F := mem_homs.1 mg
    apply (post_value F).trans
    apply h.function_ext (h.compose_function F.func L.func) (pf F).func
    exact fun x mx => (h.compose_value F.func mx).trans ((ev _ (h.value_mem F.func mx)).trans (point F mx))
  refine ⟨f,⟨L,post_eq⟩,fun q ⟨Q,eqn⟩ => h.function_ext Q.func L.func (fun x mx => ?_)⟩
  have F := D.from_linear A rr B mx
  have same := (post_value (e:=q) F).symm.trans (congrArg (h.value · (D.fromElement X x)) eqn)
  exact (congrArg (h.value q) (D.from_at_vector rr B mx).symm).trans ((h.compose_value F.func vmem).symm.trans
    ((congrArg (h.value · D.vector) same).trans (ev x mx).symm))

theorem hom_zero (B : RightModule h R X) (C : RightModule h R Y)
    (zero : ∀ q, Linear h (R 0) X Y q → ∀ x, r x (X 0) → h.value q x=Y 1) {p : M}
    (P : Linear h (ring (h:=h) R G 0) (phi (h:=h) R G X) (phi (h:=h) R G Y) p) :
    ∀ a, r a (phi (h:=h) R G X 0) → h.value p a=phi (h:=h) R G Y 1 := by
  obtain ⟨q,⟨Q,rfl⟩,_⟩ := D.post_fullyFaithful A rr B C P
  intro a ma
  have F := mem_homs.1 ma
  apply (post_value F).trans
  apply h.function_ext (h.compose_function F.func Q.func) (zero_linear h A C).func
  exact fun x mx => (h.compose_value F.func mx).trans ((zero q Q _ (h.value_mem F.func mx)).trans (constantMap_value h _ mx).symm)

end FreeSummand
end
end Cotorsion.GBC.InternalModule.CoherentEnd
