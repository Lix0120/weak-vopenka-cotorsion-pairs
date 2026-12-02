import WvpCpc.GBC.FunctionComprehension

namespace Cotorsion.GBC.Model
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

def ClassMap (f : M → M) : Prop := {z | ∃ x, z = h.opair x (f x)} ∈ classes

def classGraph (f : M → M) : Set M := {z | ∃ x, z = h.opair x (f x)}

theorem rel_classGraph {f : M → M} {x y : M} : Rel r (h.classGraph f) x y ↔ y = f x := by
  rw [h.rel_iff]
  exact ⟨fun ⟨z,e⟩ => by obtain ⟨rfl,he⟩ := h.opair_inj e; exact he,fun he => ⟨x,by rw [he]⟩⟩

theorem classMap_iff {f : M → M} : h.ClassMap f ↔ {z | ∃ x y, z = h.opair x y ∧ y = f x} ∈ classes := by simp [ClassMap]

theorem classMap_of_elementary {n k : ℕ} {f : M → M} (p : Elementary k (n+2)) (K : Fin k → Set M) (hK : ∀ i, K i ∈ classes)
    (v : Fin n → M) (e : ∀ x y, p.realize r K (Fin.cons y (Fin.cons x v)) ↔ y = f x) : h.ClassMap f := by
  have H := h.elementary_graph p K hK v
  simp_rw [e] at H
  exact h.classMap_iff.2 H

theorem ClassMap.comp {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) : h.ClassMap (g ∘ f) := by
  let p : Elementary 2 2 := .ex ((Elementary.relation 0 (Fin.succ (Fin.succ 0)) 0).conj (.relation 1 0 1))
  apply h.classMap_of_elementary p ![h.classGraph f,h.classGraph g] (fun i => by fin_cases i <;> first | exact hf | exact hg) Fin.elim0
  intro x y
  simp [p,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_relation,Matrix.cons_val_zero,Matrix.cons_val_one,h.rel_classGraph]
  change (∃ a, a = f x ∧ y = g a) ↔ _
  simp [Function.comp]

theorem ClassMap.pair {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) : h.ClassMap (fun x => h.opair (f x) (g x)) := by
  let p : Elementary 2 2 := .ex (.ex ((Elementary.relation 0 (Fin.succ (Fin.succ (Fin.succ 0))) 1).conj
    ((Elementary.relation 1 (Fin.succ (Fin.succ (Fin.succ 0))) 0).conj (.ordered 1 0 (Fin.succ (Fin.succ 0))))))
  apply h.classMap_of_elementary p ![h.classGraph f,h.classGraph g] (fun i => by fin_cases i <;> first | exact hf | exact hg) Fin.elim0
  intro x y
  simp [p,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_relation,Elementary.realize_ordered,Elementary.realize_valueOf,Matrix.cons_val_zero,Matrix.cons_val_one,h.rel_classGraph,h.ordered_iff]
  change (∃ a b, a = f x ∧ b = g x ∧ y = h.opair a b) ↔ _
  simp

theorem ClassMap.apply {f g : M → M} (hf : h.ClassMap f) (hg : h.ClassMap g) : h.ClassMap (fun x => h.value (f x) (g x)) := by
  let p : Elementary 2 2 := .ex (.ex ((Elementary.relation 0 (Fin.succ (Fin.succ (Fin.succ 0))) 1).conj
    ((Elementary.relation 1 (Fin.succ (Fin.succ (Fin.succ 0))) 0).conj (.valueOf 1 0 (Fin.succ (Fin.succ 0))))))
  apply h.classMap_of_elementary p ![h.classGraph f,h.classGraph g] (fun i => by fin_cases i <;> first | exact hf | exact hg) Fin.elim0
  intro x y
  simp [p,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_relation,Elementary.realize_ordered,Elementary.realize_valueOf,Matrix.cons_val_zero,Matrix.cons_val_one,h.rel_classGraph,h.valueOf_iff]
  change (∃ a b, a = f x ∧ b = g x ∧ y = h.value a b) ↔ _
  simp

theorem classMap_id : h.ClassMap id := h.classMap_of_elementary (Elementary.eq (k:=0) (n:=2) 0 1) Fin.elim0 (fun i => Fin.elim0 i) Fin.elim0 (fun _ _ => Iff.rfl)
theorem classMap_const (c : M) : h.ClassMap (fun _ => c) := h.classMap_of_elementary (Elementary.eq (k:=0) (n:=3) 0 2) Fin.elim0 (fun i => Fin.elim0 i) ![c] (fun _ _ => Iff.rfl)

/-- A class map on a set has a set range and its graph has the same values on that set. -/
theorem ClassMap.onSet {f : M → M} (hf : h.ClassMap f) (a : M) :
    ∃ b t, IsFunction r a b t ∧ (∀ x, r x a → h.value t x = f x) ∧ ∀ y, r y b ↔ ∃ x, r x a ∧ y = f x := by
  obtain ⟨b,hb⟩ := h.replacement (h.classGraph f) hf a (fun x _ => by simp only [h.rel_classGraph]; exact ⟨_,rfl,fun _ e => e⟩)
  simp_rw [h.rel_classGraph] at hb
  obtain ⟨t,ht,ev⟩ := h.map_of_relation a b (h.classMap_iff.1 hf) (fun x hx => ⟨f x,⟨(hb _).2 ⟨x,hx,rfl⟩,rfl⟩,fun _ e => e.2⟩)
  exact ⟨b,t,ht,ev,hb⟩

private def coordinate (first : Bool) (p : M) : M := by
  classical
  exact if H : ∃ x y, p = h.opair x y then if first then H.choose else H.choose_spec.choose else h.emptySet

private theorem coordinate_pair (first : Bool) (x y : M) : h.coordinate first (h.opair x y) = if first then x else y := by
  have H : ∃ a b, h.opair x y = h.opair a b := ⟨x,y,rfl⟩
  simp only [coordinate,dif_pos H]
  obtain ⟨hx,hy⟩ := h.opair_inj H.choose_spec.choose_spec
  cases first <;> first | exact hx.symm | exact hy.symm

def first := h.coordinate true
def second := h.coordinate false
@[simp] theorem first_pair (x y : M) : h.first (h.opair x y) = x := h.coordinate_pair true x y
@[simp] theorem second_pair (x y : M) : h.second (h.opair x y) = y := h.coordinate_pair false x y

private theorem classMap_coordinate (first : Bool) : h.ClassMap (h.coordinate first) := by
  let φ : Elementary 0 3 := .disj (.ex (.ex ((Elementary.ordered 1 0 (Fin.succ (Fin.succ (Fin.succ 0)))).conj
    (.eq (Fin.succ (Fin.succ 0)) (if first then 1 else 0)))))
    ((Elementary.neg (.ex (.ex (.ordered 1 0 (Fin.succ (Fin.succ (Fin.succ 0))))))).conj (.eq 0 2))
  apply h.classMap_of_elementary φ Fin.elim0 (fun i => Fin.elim0 i) ![h.emptySet]
  intro x y
  have E : φ.realize r Fin.elim0 (Fin.cons y (Fin.cons x ![h.emptySet])) ↔
      (∃ a b, x = h.opair a b ∧ y = (if first then a else b)) ∨ (¬ ∃ a b, x = h.opair a b) ∧ y = h.emptySet := by
    cases first <;> simp only [φ,Elementary.realize_disj,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_ordered,
      Elementary.realize_neg,Elementary.realize,h.ordered_iff] <;> rfl
  rw [E]
  by_cases H : ∃ a b, x = h.opair a b
  · obtain ⟨a,b,rfl⟩ := H
    have eqv (s t : M) : h.opair a b = h.opair s t ↔ a = s ∧ b = t := ⟨h.opair_inj,fun ⟨e,f⟩ => e ▸ f ▸ rfl⟩
    simp [eqv,h.coordinate_pair,and_assoc]
  · simp only [H,not_false_eq_true,true_and]
    have e : h.coordinate first x = h.emptySet := by simp [coordinate,H]
    rw [e]
    exact ⟨fun hh => hh.elim (fun ⟨a,b,ee,_⟩ => (H ⟨a,b,ee⟩).elim) id,Or.inr⟩

theorem classMap_first : h.ClassMap h.first := h.classMap_coordinate true
theorem classMap_second : h.ClassMap h.second := h.classMap_coordinate false

end
end Cotorsion.GBC.Model
