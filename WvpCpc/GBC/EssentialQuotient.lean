import WvpCpc.GBC.MaximalDisjoint
import WvpCpc.GBC.InjectiveModules
import WvpCpc.GBC.EndSections

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X E Q : Fields M} {j q : M}

theorem Linear.injective_of_kernel (J : Linear h (R 0) X E j) (hX : RightModule h R X) (hE : RightModule h R E)
    (ker : ∀ x, r x (X 0) → h.value j x = E 1 → x = X 1) :
    ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value j x = h.value j y → x = y := by
  intro x hx y hy eqn
  obtain ⟨z,hz,ez⟩ := hX.difference hx hy
  have eq' := J.map_add z hz y hy
  rw [← ez,eqn] at eq'
  have zero := hE.add_right_cancel (h.value_mem J.func hz) hE.zero_mem (h.value_mem J.func hy)
    (eq'.symm.trans (hE.zero_add _ (h.value_mem J.func hy)).symm)
  exact ez.trans (ker _ hz zero ▸ hX.zero_add _ hy)

private theorem cyclic_preimage (h : Model r classes) (R : RingFields M) (E Q : Fields M) (q v : M) :
    ∃ T, ∀ z, r z T ↔ r z (E 0) ∧ ∃ a, r a (R 0) ∧ h.value q z = h.bin (Q 3) a v := by
  open AlgebraFormula in
  let p : SetFormula 0 := SetFormula.exIn 20 (var 1) (.eq (.app (var 2) (var 0)) (bin (var 3) (var 20) (var 4)))
  let σ (i : ℕ) : Expr (Fin 5) := .var (Fin.ofNat' 5 i)
  obtain ⟨T,mem⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![R 0,q,Q 3,v] (E 0)
  refine ⟨T,fun z => (mem z).trans ?_⟩
  rw [SetFormula.realize_compile]
  rfl

/-- Quotienting by a maximal submodule disjoint from j(X) gives an essential extension of X. -/
theorem essential_quotient (ring : RingAxioms h R) (hX : RightModule h R X) (hE : RightModule h R E)
    (J : Linear h (R 0) X E j)
    (inj : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value j x = h.value j y → x = y) :
    ∃ (Q : Fields M) (q : M), RightModule h R Q ∧ Linear h (R 0) E Q q ∧
      Essential h R X Q (h.compose j q) ∧
      ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value (h.compose j q) x = h.value (h.compose j q) y → x = y := by
  obtain ⟨K,cl,dj,maxi⟩ := maximal_disjoint hX hE J inj
  obtain ⟨Q,q,qt⟩ := cl.quotient_exists ring hE
  have lin := J.compose h hX qt.linear
  have mono := lin.injective_of_kernel hX qt.module (fun x hx eqn => by
    rw [h.compose_value J.func hx] at eqn
    exact dj x hx ((qt.kernel hE cl (h.value_mem J.func hx)).1 eqn))
  refine ⟨Q,q,qt.module,qt.linear,?_,mono⟩
  intro v hv nz
  obtain ⟨T,mem⟩ := cyclic_preimage h R E Q q v
  have tc : Closed (h := h) T R E := by
    refine ⟨fun z hz => ((mem _).1 hz).1,(mem _).2 ⟨hE.zero_mem,_,ring.zero_mem,?_⟩,?_,?_⟩
    · rw [qt.linear.map_zero h hE qt.module,qt.module.zero_smul _ hv]
    · intro a ha b hb
      obtain ⟨ea,s,hs,es⟩ := (mem _).1 ha
      obtain ⟨eb,t,ht,et⟩ := (mem _).1 hb
      exact (mem _).2 ⟨h.bin_mem hE.add_func ea eb,_,h.bin_mem ring.add_func hs ht,
        by rw [qt.linear.map_add _ ea _ eb,es,et,qt.module.add_smul _ hs _ ht _ hv]⟩
    · intro a ha x hx
      obtain ⟨ex,b,hb,eqn⟩ := (mem _).1 hx
      exact (mem _).2 ⟨h.bin_mem hE.smul_func ha ex,_,h.bin_mem ring.mul_func hb ha,
        by rw [qt.linear.map_smul _ ha _ ex,eqn,qt.module.mul_smul _ ha _ hb _ hv]⟩
  have incl : SubsetOf r K T := fun z hz => (mem _).2 ⟨cl.subset _ hz,_,ring.zero_mem,
    ((qt.kernel hE cl (cl.subset _ hz)).2 hz).trans (qt.module.zero_smul _ hv).symm⟩
  by_contra no
  have tk := maxi T tc (fun x hx xt => by
    obtain ⟨_,a,ha,ea⟩ := (mem _).1 xt
    by_contra nonzero
    apply no
    refine ⟨a,ha,x,hx,ea.symm.trans (h.compose_value J.func hx).symm,fun eqn => nonzero ?_⟩
    exact mono _ hx _ hX.zero_mem (eqn.trans (lin.map_zero h hX qt.module).symm)) incl
  obtain ⟨z,hz,eqn⟩ := qt.onto v hv
  have zT := (mem _).2 ⟨hz,_,ring.one_mem,eqn.trans (qt.module.one_smul _ hv).symm⟩
  exact nz (eqn.symm.trans ((qt.kernel hE cl hz).2 (tk ▸ zT)))

/-- A module with no proper essential extension is injective. -/
theorem orthogonal_of_no_proper_essential (ring : RingAxioms h R) (hX : RightModule h R X)
    (maximal : ∀ (Y : Fields M) (j : M), RightModule h R Y → Linear h (R 0) X Y j →
      (∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value j x = h.value j y → x = y) →
      Essential h R X Y j → ∀ y, r y (Y 0) → ∃ x, r x (X 0) ∧ h.value j x = y)
    (C : Fin 2 → Set M) (hA : RightModule h R E) : Orthogonal h C R E X := by
  apply orthogonal_of_injective hX _ C hA
  intro Y hY i I mono
  obtain ⟨Q,q,hQ,L,ess,inj⟩ := essential_quotient ring hX hY I mono
  have J := I.compose h hX L
  obtain ⟨s,S,ret,_⟩ := J.inverse hX hQ (maximal Q _ hQ J inj ess) inj
  refine ⟨h.compose q s,L.compose h hY S,fun x hx => ?_⟩
  rw [h.compose_value L.func (h.value_mem I.func hx),← h.compose_value I.func hx,ret _ hx]

end Cotorsion.GBC.InternalModule
