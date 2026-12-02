import WvpCpc.GBC.ClassMaps

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
open scoped Classical

theorem ClassMap.preimage {f : M → M} (hf : h.ClassMap f) {A : Set M} (hA : A ∈ classes) : f ⁻¹' A ∈ classes := by
  let p : Elementary 2 1 := .ex ((Elementary.relation 0 1 0).conj (.pred 1 0))
  let K := ![h.classGraph f,A]
  have H := h.comprehension p K (fun i => by fin_cases i <;> first | exact hf | exact hA) Fin.elim0
  have e : p.classOf r K Fin.elim0 = f ⁻¹' A := by
    ext x
    simp [p,K,Elementary.classOf,Elementary.realize,h.rel_classGraph,Set.mem_def]
    rfl
  exact e ▸ H

theorem ClassMap.equalizer {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) : {x | f x = g x} ∈ classes := by
  let p : Elementary 2 1 := .ex ((Elementary.relation 0 1 0).conj (.relation 1 1 0))
  let K := ![h.classGraph f,h.classGraph g]
  have H := h.comprehension p K (fun i => by fin_cases i <;> first | exact hf | exact hg) Fin.elim0
  have e : p.classOf r K Fin.elim0 = {x | f x = g x} := by ext x; simp [p,K,Elementary.classOf,h.rel_classGraph]
  exact e ▸ H

theorem ClassMap.ite {C : Set M} (hC : C ∈ classes) {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) :
    h.ClassMap (fun x => if _ : x ∈ C then f x else g x) := by
  classical
  let p : Elementary 3 2 := .conj ((Elementary.pred 0 1).imp (.relation 1 1 0)) ((Elementary.neg (.pred 0 1)).imp (.relation 2 1 0))
  let K := ![C,h.classGraph f,h.classGraph g]
  apply h.classMap_of_elementary p K (fun i => by fin_cases i <;> first | exact hC | exact hf | exact hg) Fin.elim0
  intro x y
  change _ ↔ y = (if _ : x ∈ C then f x else g x)
  simp [p,K,Elementary.realize,h.rel_classGraph]
  by_cases e : C x <;> simp [e,Set.mem_def]

theorem classMap_unionSet : h.ClassMap h.unionSet := by
  let p : Elementary 0 2 := .all ((Elementary.mem 0 1).iff (.ex ((Elementary.mem 0 (Fin.succ (Fin.succ (Fin.succ 0)))).conj (.mem 1 0))))
  apply h.classMap_of_elementary p Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
  intro x y
  simp only [p,Elementary.realize,Elementary.realize_iff,Elementary.realize_ex,Elementary.realize_conj]
  change (∀ z, r z y ↔ ∃ t, r t x ∧ r z t) ↔ _
  exact ⟨fun e => h.extensional _ _ (fun z => (e z).trans (h.mem_unionSet _ _).symm),fun e => e ▸ h.mem_unionSet x⟩

theorem classMap_successor : h.ClassMap h.successor := by
  apply h.classMap_of_elementary (Elementary.successorOf (k:=0) (n:=2) 1 0) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0
  intro x y
  rw [Elementary.realize_successorOf]
  exact ⟨fun e => h.extensional _ _ (fun z => (e z).trans (h.mem_successor _ _).symm),fun e => e ▸ h.mem_successor x⟩

def classValue (G : Set M) (x : M) : M := by
  classical
  exact if H : ∃ y, Rel r G x y then H.choose else h.emptySet

theorem classValue_rel {G : Set M} {x : M} (H : ∃ y, Rel r G x y) : Rel r G x (h.classValue G x) := by
  simpa [classValue,H] using H.choose_spec

theorem classMap_classValue {G : Set M} (hG : G ∈ classes)
    (uniq : ∀ x y z, Rel r G x y → Rel r G x z → y = z) : h.ClassMap (h.classValue G) := by
  let p : Elementary 1 3 := .disj (.relation 0 1 0) ((Elementary.neg (.ex (.relation 0 (Fin.succ (Fin.succ 0)) 0))).conj (.eq 0 2))
  apply h.classMap_of_elementary p (fun _ => G) (fun _ => hG) ![h.emptySet]
  intro x y
  simp only [p,Elementary.realize_disj,Elementary.realize_conj,Elementary.realize_neg,Elementary.realize_relation,Elementary.realize_ex,Elementary.realize]
  change (Rel r G x y ∨ (¬ ∃ t, Rel r G x t) ∧ y = h.emptySet) ↔ _
  by_cases e : ∃ t, Rel r G x t
  · simp only [e,not_true_eq_false,false_and,or_false]
    exact ⟨fun hy => uniq _ _ _ hy (h.classValue_rel e),fun eq => eq ▸ h.classValue_rel e⟩
  · simp only [e,not_false_eq_true,true_and,classValue,dif_neg e]
    exact ⟨fun hy => hy.elim (fun ht => (e ⟨_,ht⟩).elim) id,Or.inr⟩

/-- Global choice gives a total class map selecting a value from each nonempty internal class fiber. -/
theorem choiceMap {F : Set M} (hF : F ∈ classes) : ∃ f : M → M, h.ClassMap f ∧ ∀ x, (∃ y, Rel r F x y) → Rel r F x (f x) := by
  obtain ⟨G,hG,sub,sel⟩ := h.class_uniformization hF
  have lift {x y : M} (e : Rel r G x y) : Rel r F x y := by
    obtain ⟨z,hz,he⟩ := e
    exact ⟨z,sub hz,he⟩
  refine ⟨h.classValue G,h.classMap_classValue hG (fun x y z hy hz => (sel x ⟨y,lift hy⟩).unique hy hz),fun x e => ?_⟩
  exact lift (h.classValue_rel (sel x e).exists)

/-- Ordinal recursion for a class map of the entire history. All initial restrictions are internal sets. -/
theorem ClassMap.recursion {f : M → M} (hf : h.ClassMap f) :
    ∃ G ∈ classes, (∀ p ∈ G, ∃ a y, OrdinalIn r a ∧ OrderedPair r a y p) ∧
      ∀ a, OrdinalIn r a → (∃! y, Rel r G a y) ∧
        ∃ s, (∀ p, r p s ↔ p ∈ G ∧ InDomain r a p) ∧ ∀ y, Rel r G a y ↔ y = f s := by
  obtain ⟨G,hG,dom,rec⟩ := h.classRecursion (F:=h.classGraph f) hf (fun s => by
    simp only [h.rel_classGraph]; exact ⟨_,rfl,fun _ e => e⟩)
  refine ⟨G,hG,dom,fun a ha => ?_⟩
  obtain ⟨u,s,hs,he⟩ := rec a ha
  exact ⟨u,s,hs,fun y => (he y).trans h.rel_classGraph⟩

end
end Cotorsion.GBC.Model
