import WvpCpc.GBC.EssentialExtensions
import WvpCpc.GBC.Zorn

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Model
include h in
theorem maximal_subset (P : M) (nonempty : ∃ x, r x P)
    (closed : ∀ C, (∃ x, r x C) → SubsetOf r C P →
      (∀ x, r x C → ∀ y, r y C → SubsetOf r x y ∨ SubsetOf r y x) → r (h.unionSet C) P) :
    ∃ x, r x P ∧ ∀ y, r y P → SubsetOf r x y → y = x := by
  let L := {z | ∃ x y, z = h.opair x y ∧ SubsetOf r x y ∧ x ≠ y}
  have c : L ∈ classes := by
    have cls := h.elementary_graph ((Elementary.subsetOf (k := 0) (n := 2) 1 0).conj (.neg (.eq 1 0))) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
    simpa only [Elementary.realize_conj,Elementary.realize_subsetOf,Elementary.realize_neg,Elementary.realize,Fin.cons_zero,Fin.cons_one] using cls
  have rel (a b : M) : Rel r L a b ↔ SubsetOf r a b ∧ a ≠ b := by
    rw [h.rel_iff]
    constructor
    · rintro ⟨x,y,e,hh⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj e
      exact hh
    · exact fun hh => ⟨a,b,rfl,hh⟩
  have trans {a b d : M} (u : Rel r L a b) (v : Rel r L b d) : Rel r L a d := by
    obtain ⟨ab,ne⟩ := (rel _ _).1 u
    obtain ⟨bd,_⟩ := (rel _ _).1 v
    refine (rel _ _).2 ⟨fun z hz => bd _ (ab _ hz),?_⟩
    rintro rfl
    exact ne (h.extensional _ _ (fun z => ⟨ab z,bd z⟩))
  obtain ⟨x,hx,maxi⟩ := h.zorn P c (fun a _ e => ((rel _ _).1 e).2 rfl) trans (fun C cp cmp => by
    by_cases n : ∃ a, r a C
    · refine ⟨_,closed C n cp (fun a ha b hb => ?_),fun a ha => ?_⟩
      · rcases cmp _ ha _ hb with eqn | lt | gt
        · exact Or.inl (eqn ▸ fun _ x => x)
        · exact Or.inl ((rel _ _).1 lt).1
        · exact Or.inr ((rel _ _).1 gt).1
      · by_cases e : a = h.unionSet C
        · exact Or.inl e
        · exact Or.inr ((rel _ _).2 ⟨fun z hz => (h.mem_unionSet _ _).2 ⟨a,ha,hz⟩,e⟩)
    · obtain ⟨a,ha⟩ := nonempty
      exact ⟨a,ha,fun x hx => (n ⟨x,hx⟩).elim⟩)
  refine ⟨x,hx,fun y hy sub => ?_⟩
  by_contra ne
  exact maxi y hy ((rel _ _).2 ⟨sub,Ne.symm ne⟩)
end Model

namespace InternalModule
variable {R : RingFields M} {X E : Fields M} {j : M}

private theorem disjoint_submodules (h : Model r classes) (R : RingFields M) (X E : Fields M) (j : M) :
    ∃ P, ∀ K, r K P ↔ Closed (h := h) K R E ∧ ∀ x, r x (X 0) → r (h.value j x) K → x = X 1 := by
  open AlgebraFormula in
  let p : SetFormula 0 := conjunction [
    .mem (var 2) (var 0),
    forallIn [(20,var 0),(21,var 0)] (.mem (bin (var 3) (var 20) (var 21)) (var 0)),
    forallIn [(20,var 5),(21,var 0)] (.mem (bin (var 4) (var 20) (var 21)) (var 0)),
    SetFormula.allIn 20 (var 6) ((SetFormula.mem (.app (var 8) (var 20)) (var 0)).imp (.eq (var 20) (var 7)))]
  let σ (i : ℕ) : Expr (Fin 9) := .var (Fin.ofNat' 9 i)
  let v := ![E 0,E 1,E 2,E 3,R 0,X 0,X 1,j]
  obtain ⟨P,mem⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) v (h.powerSet (E 0))
  refine ⟨P,fun K => (mem K).trans ?_⟩
  rw [SetFormula.realize_compile,h.mem_powerSet]
  simp only [p,AlgebraFormula.conjunction,AlgebraFormula.forallIn,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,
    AlgebraFormula.var,AlgebraFormula.bin,Function.update,σ,v]
  change (SubsetOf r K (E 0) ∧ r (E 1) K ∧
    (∀ x, r x K → ∀ y, r y K → r (h.bin (E 2) x y) K) ∧
    (∀ a, r a (R 0) → ∀ x, r x K → r (h.bin (E 3) a x) K) ∧
    (∀ x, r x (X 0) → r (h.value j x) K → x = X 1) ∧ (False → False)) ↔ _
  exact ⟨fun ⟨a,b,c,d,e,_⟩ => ⟨⟨a,b,c,d⟩,e⟩,fun ⟨C,e⟩ => ⟨C.subset,C.zero_mem,C.add_mem,C.smul_mem,e,id⟩⟩

/-- A maximal submodule of E disjoint from the image of j, in the given GBC model. -/
theorem maximal_disjoint (hX : RightModule h R X) (hE : RightModule h R E) (J : Linear h (R 0) X E j)
    (inj : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value j x = h.value j y → x = y) :
    ∃ K, Closed (h := h) K R E ∧ (∀ x, r x (X 0) → r (h.value j x) K → x = X 1) ∧
      ∀ T, Closed (h := h) T R E → (∀ x, r x (X 0) → r (h.value j x) T → x = X 1) → SubsetOf r K T → T = K := by
  obtain ⟨P,mem⟩ := disjoint_submodules h R X E j
  let Z := h.upair (E 1) (E 1)
  have mz (x : M) : r x Z ↔ x = E 1 := h.mem_upair.trans or_self_iff
  have hz : r Z P := (mem _).2 ⟨⟨fun x hx => (mz x).1 hx ▸ hE.zero_mem,(mz _).2 rfl,fun x hx y hy => by
    rw [(mz x).1 hx,(mz y).1 hy]; exact (mz _).2 (hE.zero_add _ hE.zero_mem),fun a ha x hx => by
    rw [(mz x).1 hx]; exact (mz _).2 (hE.smul_zero _ ha)⟩,fun x hx eqn => inj _ hx _ hX.zero_mem (((mz _).1 eqn).trans (J.map_zero h hX hE).symm)⟩
  obtain ⟨K,hK,maxi⟩ := h.maximal_subset P ⟨Z,hz⟩ (fun C n cp cmp => by
    obtain ⟨A,ca⟩ := n
    let U := h.unionSet C
    have incl {T : M} (ct : r T C) : SubsetOf r T U := fun x hx => (h.mem_unionSet _ _).2 ⟨T,ct,hx⟩
    refine (mem _).2 ⟨⟨?_,incl ca _ ((mem _).1 (cp _ ca)).1.zero_mem,?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨T,t,xt⟩ := (h.mem_unionSet _ _).1 hx
      exact ((mem _).1 (cp _ t)).1.subset _ xt
    · intro x hx y hy
      obtain ⟨S,s,xs⟩ := (h.mem_unionSet _ _).1 hx
      obtain ⟨T,t,yt⟩ := (h.mem_unionSet _ _).1 hy
      rcases cmp S s T t with st | ts
      · exact incl t _ (((mem _).1 (cp _ t)).1.add_mem _ (st _ xs) _ yt)
      · exact incl s _ (((mem _).1 (cp _ s)).1.add_mem _ xs _ (ts _ yt))
    · intro a ha x hx
      obtain ⟨T,t,xt⟩ := (h.mem_unionSet _ _).1 hx
      exact incl t _ (((mem _).1 (cp _ t)).1.smul_mem _ ha _ xt)
    · intro x hx hu
      obtain ⟨T,t,xt⟩ := (h.mem_unionSet _ _).1 hu
      exact ((mem _).1 (cp _ t)).2 _ hx xt)
  exact ⟨K,((mem _).1 hK).1,((mem _).1 hK).2,fun T cl dj => maxi T ((mem _).2 ⟨cl,dj⟩)⟩

end InternalModule
end Cotorsion.GBC
