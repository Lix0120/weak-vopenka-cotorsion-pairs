import WvpCpc.GBC.InternalSuccessor
import WvpCpc.GBC.WVPFormula

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
namespace Model
variable (h : Model r classes)
noncomputable section

def unionPair (a b : M) := h.unionSet (h.upair a b)
@[simp] theorem mem_unionPair {a b x : M} : r x (h.unionPair a b) ↔ r x a ∨ r x b := by
  rw [unionPair,h.mem_unionSet]
  constructor
  · rintro ⟨t,ht,hx⟩
    rcases h.mem_upair.1 ht with rfl | rfl <;> tauto
  · rintro (hx|hx)
    · exact ⟨a,h.mem_upair.2 (Or.inl rfl),hx⟩
    · exact ⟨b,h.mem_upair.2 (Or.inr rfl),hx⟩

private theorem pair_bound (c : M) {a b : M} (ha : r a c) (hb : r b c) : r (h.opair a b) (h.powerSet (h.powerSet c)) := by
  apply (h.mem_powerSet _ _).2
  intro z hz
  apply (h.mem_powerSet _ _).2
  intro w hw
  rcases h.mem_upair.1 hz with rfl | rfl
  · exact (or_self_iff.1 (h.mem_upair.1 hw)) ▸ ha
  · exact (h.mem_upair.1 hw).elim (fun e => e ▸ ha) (fun e => e ▸ hb)

private theorem product_exists (a b : M) : ∃ c, ∀ z, r z c ↔ ∃ x, r x a ∧ ∃ y, r y b ∧ z = h.opair x y := by
  let φ : Elementary 0 3 := Elementary.ex ((Elementary.mem 0 (Fin.succ (Fin.succ 0))).conj (Elementary.ex
    ((Elementary.mem 0 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))).conj (Elementary.ordered 1 0 (Fin.succ (Fin.succ 0))))))
  obtain ⟨c,hc⟩ := h.separate φ Fin.elim0 (fun i => Fin.elim0 i) ![a,b] (h.powerSet (h.powerSet (h.unionPair a b)))
  refine ⟨c,fun z => ?_⟩
  have e := hc z
  simp only [φ,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_ordered,Elementary.realize,h.ordered_iff,
    Fin.cons_succ,Fin.cons_zero,Matrix.cons_val_zero,Matrix.cons_val_one] at e
  refine e.trans ⟨And.right,fun ⟨x,hx,y,hy,he⟩ => ⟨?_,x,hx,y,hy,he⟩⟩
  exact he ▸ h.pair_bound _ (h.mem_unionPair.2 (Or.inl hx)) (h.mem_unionPair.2 (Or.inr hy))

def product (a b : M) := (h.product_exists a b).choose

theorem mem_product {a b z : M} : r z (h.product a b) ↔ ∃ x, r x a ∧ ∃ y, r y b ∧ z = h.opair x y := (h.product_exists a b).choose_spec z

theorem pair_mem_product {a b x y : M} : r (h.opair x y) (h.product a b) ↔ r x a ∧ r y b := by
  rw [h.mem_product]
  exact ⟨fun ⟨x',hx,y',hy,e⟩ => ⟨(h.opair_inj e).1 ▸ hx,(h.opair_inj e).2 ▸ hy⟩,fun ⟨hx,hy⟩ => ⟨x,hx,y,hy,rfl⟩⟩

include h in
/-- The restriction of an internal functional class to a set is a set graph. -/
theorem function_restriction {F : Set M} (hF : F ∈ classes) (a : M) (func : ∀ i, r i a → ∃! y, Rel r F i y) :
    ∃ f, ∀ z, r z f ↔ z ∈ F ∧ InDomain r a z := by
  obtain ⟨b,hb⟩ := h.replacement F hF a func
  obtain ⟨f,hf⟩ := h.separation F hF (h.product a b)
  refine ⟨f,fun z => (hf z).trans ⟨?_,?_⟩⟩
  · rintro ⟨hz,hFz⟩
    obtain ⟨i,hi,y,_,e⟩ := h.mem_product.1 hz
    exact ⟨hFz,i,hi,y,h.ordered_iff.2 e⟩
  · rintro ⟨hFz,i,hi,y,e⟩
    exact ⟨h.mem_product.2 ⟨i,hi,y,(hb y).2 ⟨i,hi,z,hFz,e⟩,h.ordered_iff.1 e⟩,hFz⟩

include h in
theorem functionSpace_exists (a b : M) : ∃ t, ∀ f, r f t ↔ IsFunction r a b f := by
  let φ : Elementary 0 3 := AlgebraFormula.function.compile fun n => .var (match n with | 0 => 1 | 1 => 2 | _ => 0)
  obtain ⟨t,ht⟩ := h.separate φ Fin.elim0 (fun i => Fin.elim0 i) ![a,b] (h.powerSet (h.product a b))
  refine ⟨t,fun f => ?_⟩
  have e : φ.realize r Fin.elim0 (Fin.cons f ![a,b]) ↔ IsFunction r a b f :=
    (SetFormula.realize_compile h _ _ _ _).trans (GraphFormula.interpret_function h _ _)
  rw [ht,e]
  refine ⟨And.right,fun H => ⟨(h.mem_powerSet _ _).2 (fun z hz => ?_),H⟩⟩
  obtain ⟨x,y,hx,hy,he⟩ := H.1 z hz
  exact h.mem_product.2 ⟨x,hx,y,hy,h.ordered_iff.1 he⟩

def functions (a b : M) := (h.functionSpace_exists a b).choose

theorem mem_functions {a b f : M} : r f (h.functions a b) ↔ IsFunction r a b f := (h.functionSpace_exists a b).choose_spec f

theorem value_eq_of_entry {a b f i y : M} (hf : IsFunction r a b f) (hi : r i a) (hy : GraphEntry r f i y) : h.value f i = y := by
  apply Eq.symm
  apply h.valueOf_iff.1
  refine fun z => ⟨fun hz => ⟨y,hy,hz⟩,?_⟩
  rintro ⟨w,hw,hz⟩
  exact (hf.2 i hi).unique hw hy ▸ hz

theorem entry_value {a b f i : M} (hf : IsFunction r a b f) (hi : r i a) : GraphEntry r f i (h.value f i) := by
  obtain ⟨y,hy,_⟩ := hf.2 i hi
  exact h.value_eq_of_entry hf hi hy ▸ hy

theorem value_mem {a b f i : M} (hf : IsFunction r a b f) (hi : r i a) : r (h.value f i) b := by
  obtain ⟨x,y,_,hy,e⟩ := hf.1 _ (h.graphEntry_iff.1 (h.entry_value hf hi))
  exact (h.opair_inj (h.ordered_iff.1 e)).2 ▸ hy

theorem function_ext {a b f g : M} (hf : IsFunction r a b f) (hg : IsFunction r a b g)
    (he : ∀ i, r i a → h.value f i = h.value g i) : f = g := by
  have sub {f g : M} (hf : IsFunction r a b f) (hg : IsFunction r a b g) (eq : ∀ i, r i a → h.value f i = h.value g i) : SubsetOf r f g := by
    intro p hp
    obtain ⟨x,y,hx,_,ep⟩ := hf.1 p hp
    have e := (h.value_eq_of_entry hf hx ⟨p,hp,ep⟩).symm.trans (eq x hx)
    exact h.ordered_iff.1 ep ▸ e ▸ h.graphEntry_iff.1 (h.entry_value hg hx)
  exact h.extensional _ _ (fun z => ⟨sub hf hg he z,sub hg hf (fun i hi => (he i hi).symm) z⟩)

end
end Model
end Cotorsion.GBC
