import WvpCpc.GBC.QuotientSets

namespace Cotorsion.GBC.InternalModule
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X : Fields M} {S : M}
noncomputable section

theorem Closed.inverse (cl : Closed (h:=h) S R X) (ring : RingAxioms h R) (src : RightModule h R X) {x : M} (hx : r x S) :
    ∃ y, r y S ∧ h.bin (X 2) y x = X 1 := by
  obtain ⟨a,ha,e⟩ := ring.inverse (R 2) ring.one_mem
  refine ⟨h.bin (X 3) a x,cl.smul_mem a ha x hx,?_⟩
  have E := src.add_smul _ ha _ ring.one_mem _ (cl.subset _ hx)
  rwa [e,src.zero_smul _ (cl.subset _ hx),src.one_smul _ (cl.subset _ hx),eq_comm] at E

theorem Additive.interchange {U z o : M} (A : Additive h U z o) {a b c d : M} (ha : r a U) (hb : r b U) (hc : r c U) (hd : r d U) :
    h.bin o (h.bin o a b) (h.bin o c d) = h.bin o (h.bin o a c) (h.bin o b d) := by
  rw [A.assoc _ ha _ hb _ (h.bin_mem A.add_func hc hd), ← A.assoc _ hb _ hc _ hd,A.comm _ hb _ hc,A.assoc _ hc _ hb _ hd,
    ← A.assoc _ ha _ hc _ (h.bin_mem A.add_func hb hd)]

private theorem cosetRelation_exists (U A S : M) : ∃ E, SubsetOf r E (h.product U U) ∧ ∀ x y, r (h.opair x y) E ↔ r x U ∧ r y U ∧ ∃ s, r s S ∧ x = h.bin A s y := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .ex 3 (.ex 4 (.conj (.eq (v 0) (.pair (v 3) (v 4))) (.exIn 5 (v 2) (.eq (v 3) (.app (.app (v 1) (v 5)) (v 4))))))
  let σ : ℕ → Expr (Fin 3) := fun i => .var (match i with | 0 => 0 | 1 => 1 | _ => 2)
  obtain ⟨E,he⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![A,S] (h.product U U)
  refine ⟨E,fun z hz => ((he _).1 hz).1,fun x y => ?_⟩
  rw [he,h.pair_mem_product,SetFormula.realize_compile h]
  have e (a b : M) : h.opair x y = h.opair a b ↔ x = a ∧ y = b := ⟨h.opair_inj,fun ⟨e,f⟩ => e ▸ f ▸ rfl⟩
  simp [p,v,σ,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,e,and_assoc,Model.bin]
  intro _ _
  rfl

def cosetRelation (h : Model r classes) (X : Fields M) (S : M) := (cosetRelation_exists (h:=h) (X 0) (X 2) S).choose

theorem mem_cosetRelation {x y : M} : r (h.opair x y) (cosetRelation h X S) ↔
    r x (X 0) ∧ r y (X 0) ∧ ∃ s, r s S ∧ x = h.bin (X 2) s y := (cosetRelation_exists (h:=h) _ _ _).choose_spec.2 _ _

theorem Closed.cosetSetoid (cl : Closed (h:=h) S R X) (ring : RingAxioms h R) (src : RightModule h R X) :
    h.SetoidOn (X 0) (cosetRelation h X S) := by
  refine ⟨fun x hx => mem_cosetRelation.2 ⟨hx,hx,X 1,cl.zero_mem,(src.zero_add x hx).symm⟩,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨_,_,s,hs,ex⟩ := mem_cosetRelation.1 e
    obtain ⟨t,ht,et⟩ := cl.inverse ring src hs
    refine mem_cosetRelation.2 ⟨hy,hx,t,ht,?_⟩
    rw [ex,← src.assoc _ (cl.subset _ ht) _ (cl.subset _ hs) _ hy,et,src.zero_add _ hy]
  · intro x hx y hy z hz e f
    obtain ⟨_,_,s,hs,ex⟩ := mem_cosetRelation.1 e
    obtain ⟨_,_,t,ht,ey⟩ := mem_cosetRelation.1 f
    exact mem_cosetRelation.2 ⟨hx,hz,h.bin (X 2) s t,cl.add_mem _ hs _ ht,by
      rw [ex,ey,src.assoc _ (cl.subset _ hs) _ (cl.subset _ ht) _ hz]⟩

theorem Closed.coset_add (cl : Closed (h:=h) S R X) (src : RightModule h R X) {x y a b : M}
    (e : r (h.opair x a) (cosetRelation h X S)) (f : r (h.opair y b) (cosetRelation h X S)) :
    r (h.opair (h.bin (X 2) x y) (h.bin (X 2) a b)) (cosetRelation h X S) := by
  obtain ⟨hx,ha,s,hs,ex⟩ := mem_cosetRelation.1 e
  obtain ⟨hy,hb,t,ht,ey⟩ := mem_cosetRelation.1 f
  exact mem_cosetRelation.2 ⟨h.bin_mem src.add_func hx hy,h.bin_mem src.add_func ha hb,h.bin (X 2) s t,cl.add_mem _ hs _ ht,
    ex ▸ ey ▸ src.interchange (cl.subset _ hs) ha (cl.subset _ ht) hb⟩

theorem Closed.coset_smul (cl : Closed (h:=h) S R X) (src : RightModule h R X) {x y a : M} (ha : r a (R 0))
    (e : r (h.opair x y) (cosetRelation h X S)) : r (h.opair (h.bin (X 3) a x) (h.bin (X 3) a y)) (cosetRelation h X S) := by
  obtain ⟨hx,hy,s,hs,ex⟩ := mem_cosetRelation.1 e
  exact mem_cosetRelation.2 ⟨h.bin_mem src.smul_func ha hx,h.bin_mem src.smul_func ha hy,h.bin (X 3) a s,cl.smul_mem _ ha _ hs,
    ex ▸ src.smul_add _ ha _ (cl.subset _ hs) _ hy⟩

end
end Cotorsion.GBC.InternalModule
