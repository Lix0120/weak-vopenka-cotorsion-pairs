import WvpCpc.GBC.WilsonNaturalRecursion
import WvpCpc.GBC.EssentialExtensions

namespace Cotorsion.GBC.Wilson.NaturalNumbers
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

/-- Recursion on the internal natural numbers with a parameter from an internal set. -/
theorem recursion_with_parameter {A B f₀ : M} (hf₀ : IsFunction r A B f₀) {step : M → M} (cstep : h.ClassMap step)
    (closed : ∀ a, r a A → ∀ x, r x B → r (step (h.opair a x)) B) :
    ∃ f, IsFunction r N.set (h.functions A B) f ∧ (∀ a, r a A → h.bin f h.emptySet a = h.value f₀ a) ∧
      ∀ n, r n N.set → ∀ a, r a A → h.bin f (h.successor n) a = step (h.opair a (h.bin f n a)) := by
  let v (p : M) := step (h.opair (h.second p) (h.value (h.first p) (h.second p)))
  have cv : h.ClassMap v := (h.classMap_second.pair h (h.classMap_first.apply h h.classMap_second)).comp h cstep
  let next (g : M) := h.table v cv g A
  have cn : h.ClassMap next := cv.table h (h.classMap_const A)
  have ev (g a : M) (ha : r a A) : h.value (next g) a = step (h.opair a (h.value g a)) := by simp [next,h.table_val _ _ _ _ ha,v]
  have fn {g : M} (hg : IsFunction r A B g) : IsFunction r A B (next g) := by
    obtain ⟨_,F,_⟩ := h.table_function cv g A
    exact h.IsFunction_of_values F (fun a ha => ev g a ha ▸ closed a ha _ (h.value_mem hg ha))
  obtain ⟨_,f,hf,ez,es⟩ := N.iteration cn f₀
  have cl := ((h.classMap_const f).apply h h.classMap_id).membership h (h.classMap_const (h.functions A B))
  have ff := N.induction_class cl (show r (h.value f h.emptySet) _ from ez ▸ h.mem_functions.2 hf₀) (fun n hn ih =>
    show r (h.value f (h.successor n)) _ from es n hn ▸ h.mem_functions.2 (fn (h.mem_functions.1 ih)))
  exact ⟨f,h.IsFunction_of_values hf ff,fun a _ => congrArg (fun z => h.value z a) ez,fun n hn a ha =>
    (congrArg (fun z => h.value z a) (es n hn)).trans (ev _ a ha)⟩

private theorem add_exists : ∃ f, IsFunction r N.set (h.functions N.set N.set) f ∧
    (∀ a, r a N.set → h.bin f h.emptySet a = a) ∧
    ∀ n, r n N.set → ∀ a, r a N.set → h.bin f (h.successor n) a = h.successor (h.bin f n a) := by
  obtain ⟨f,F,z,s⟩ := N.recursion_with_parameter (h.identity_function N.set) (h.classMap_second.comp h h.classMap_successor)
    (fun a _ _ hx => by simpa using N.succ hx)
  exact ⟨f,F,fun a ha => (z a ha).trans (h.identity_value ha),fun n hn a ha => by simpa using s n hn a ha⟩

def addition := N.add_exists.choose
theorem addition_function : IsFunction r N.set (h.functions N.set N.set) N.addition := N.add_exists.choose_spec.1

def plus (x y : M) := h.bin N.addition x y
theorem plus_mem {x y : M} (hx : r x N.set) (hy : r y N.set) : r (N.plus x y) N.set := h.bin_mem N.addition_function hx hy
theorem plus_class {f g : M → M} (cf : h.ClassMap f) (cg : h.ClassMap g) : h.ClassMap (fun p => N.plus (f p) (g p)) :=
  ((h.classMap_const N.addition).apply h cf).apply h cg
theorem zero_plus {a : M} (ha : r a N.set) : N.plus h.emptySet a = a := N.add_exists.choose_spec.2.1 a ha
theorem succ_plus {n a : M} (hn : r n N.set) (ha : r a N.set) : N.plus (h.successor n) a = h.successor (N.plus n a) := N.add_exists.choose_spec.2.2 _ hn _ ha

private theorem mul_exists : ∃ f, IsFunction r N.set (h.functions N.set N.set) f ∧
    (∀ a, r a N.set → h.bin f h.emptySet a = h.emptySet) ∧
    ∀ n, r n N.set → ∀ a, r a N.set → h.bin f (h.successor n) a = N.plus a (h.bin f n a) := by
  obtain ⟨_,f₀,hf₀,ef,_⟩ := (h.classMap_const h.emptySet).onSet h N.set
  have zero (a : M) (ha : r a N.set) : h.value f₀ a = h.emptySet := ef a ha
  have ft := h.IsFunction_of_values hf₀ (fun a ha => zero a ha ▸ N.zero)
  obtain ⟨f,F,z,s⟩ := N.recursion_with_parameter ft (N.plus_class h.classMap_first h.classMap_second)
    (fun a ha x hx => by simpa using N.plus_mem ha hx)
  exact ⟨f,F,fun a ha => (z a ha).trans (zero a ha),fun n hn a ha => by simpa using s n hn a ha⟩

def multiplication := N.mul_exists.choose
theorem multiplication_function : IsFunction r N.set (h.functions N.set N.set) N.multiplication := N.mul_exists.choose_spec.1

def times (x y : M) := h.bin N.multiplication x y
theorem times_mem {x y : M} (hx : r x N.set) (hy : r y N.set) : r (N.times x y) N.set := h.bin_mem N.multiplication_function hx hy
theorem times_class {f g : M → M} (cf : h.ClassMap f) (cg : h.ClassMap g) : h.ClassMap (fun p => N.times (f p) (g p)) :=
  ((h.classMap_const N.multiplication).apply h cf).apply h cg
theorem zero_times {a : M} (ha : r a N.set) : N.times h.emptySet a = h.emptySet := N.mul_exists.choose_spec.2.1 a ha
theorem succ_times {n a : M} (hn : r n N.set) (ha : r a N.set) : N.times (h.successor n) a = N.plus a (N.times n a) := N.mul_exists.choose_spec.2.2 _ hn _ ha

/-- Induction for two class functions on the internal natural numbers. -/
theorem induction_eq {f g : M → M} (cf : h.ClassMap f) (cg : h.ClassMap g) (zero : f h.emptySet = g h.emptySet)
    (succ : ∀ i, r i N.set → f i = g i → f (h.successor i) = g (h.successor i)) :
    ∀ i, r i N.set → f i = g i := N.induction_class (cf.equalizer h cg) zero succ

end
end Cotorsion.GBC.Wilson.NaturalNumbers
