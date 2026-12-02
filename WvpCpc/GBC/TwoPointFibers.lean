import WvpCpc.GBC.InfiniteCardinality

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem Injection.prod_map {A B C D f g : M} (i : Injection h A B f) (j : Injection h C D g) :
    ∃ t, Injection h (h.product A C) (h.product B D) t := by
  let c := ((h.classMap_const f).apply h h.classMap_first).pair h ((h.classMap_const g).apply h h.classMap_second)
  obtain ⟨_,t,ft,ev,_⟩ := c.onSet h (h.product A C)
  have eq (x y : M) (hx : r x A) (hy : r y C) : h.value t (h.opair x y)=h.opair (h.value f x) (h.value g y) := by
    simpa using ev _ (h.pair_mem_product.2 ⟨hx,hy⟩)
  refine ⟨t,h.IsFunction_of_values ft (fun p hp => ?_),?_⟩
  · obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hp
    exact eq _ _ hx hy ▸ h.pair_mem_product.2 ⟨h.value_mem i.func hx,h.value_mem j.func hy⟩
  · intro p hp q hq e
    obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hp
    obtain ⟨s,hs,u,hu,rfl⟩ := h.mem_product.1 hq
    obtain ⟨ab,cd⟩ := h.opair_inj ((eq _ _ hx hy).symm.trans (e.trans (eq _ _ hs hu)))
    exact congrArg₂ h.opair (i.inj _ hx _ hs ab) (j.inj _ hy _ hu cd)

namespace ModelOps
variable (h)

theorem not_injection_power_self (A f : M) : ¬ Injection h (h.powerSet A) A f := by
  intro i
  let im := h.value f
  have cm : h.ClassMap im := (h.classMap_const f).apply h h.classMap_id
  obtain ⟨g,cg,spec⟩ := partial_inverse h cm (h.powerSet A)
  obtain ⟨S,hS⟩ := h.separation _ (h.class_neg (h.classMap_id.membership h cg)) A
  have pw : r S (h.powerSet A) := (h.mem_powerSet _ _).2 (fun x hx => ((hS x).1 hx).1)
  have x := h.value_mem i.func pw
  have back := spec (im S) ⟨S,pw,rfl⟩
  have same : g (im S)=S := i.inj _ back.1 _ pw back.2
  have e : r (im S) S ↔ ¬r (im S) S := by
    have t := hS (im S)
    change r (im S) S ↔ r (im S) A ∧ ¬r (im S) (g (im S)) at t
    rw [same] at t
    exact t.trans (and_iff_right x)
  exact (fun nx => nx (e.2 nx)) (fun m => e.1 m m)

end ModelOps

namespace NaturalNumbers
variable (N : NaturalNumbers h)

/-- A union of sets with at most two elements, indexed by D, injects into D × ω. -/
theorem injection_of_fibers_two (D X : M) {C : Set M} (cC : C ∈ classes)
    (cover : ∀ x, r x X → ∃ d, r d D ∧ h.opair d x ∈ C)
    (two : ∀ d, r d D → ∀ x, r x X → h.opair d x ∈ C → ∀ y, r y X → h.opair d y ∈ C →
      ∀ z, r z X → h.opair d z ∈ C → x≠z → y≠z → x=y) :
    ∃ f, Injection h X (h.product D N.set) f := by
  classical
  let E := {p | r (h.second p) D ∧ h.opair (h.second p) (h.first p) ∈ C}
  have cE : E ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    ((h.classMap_second.pair h h.classMap_first).preimage h cC)
  obtain ⟨d,cd,ed⟩ := h.choiceMap cE
  have de (x y : M) : Rel r E x y ↔ r y D ∧ h.opair y x ∈ C := by simp [h.rel_iff,E]
  have has (x : M) (hx : r x X) : r (d x) D ∧ h.opair (d x) x ∈ C :=
    (de _ _).1 (ed x (by obtain ⟨v,vh⟩ := cover x hx; exact ⟨v,(de _ _).2 vh⟩))
  let T := {p | r (h.second p) X ∧ p ∈ C}
  have cT : T ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const X)) cC
  obtain ⟨v,cv,ev⟩ := h.choiceMap cT
  have ve (d x : M) : Rel r T d x ↔ r x X ∧ h.opair d x ∈ C := by simp [T,h.rel_iff]
  have root (x : M) (hx : r x X) := (ve (d x) _).1 (ev _ ⟨x,(ve _ _).2 ⟨hx,(has x hx).2⟩⟩)
  let bit (x : M) := if x=v (d x) then h.emptySet else h.successor h.emptySet
  have cb : h.ClassMap bit := Model.ClassMap.ite h (h.classMap_id.equalizer h (cd.comp h cv)) (h.classMap_const _) (h.classMap_const _)
  obtain ⟨_,f,ff,val,_⟩ := (cd.pair h cb).onSet h X
  have bit_mem (x : M) : r (bit x) N.set := by dsimp [bit]; split_ifs <;> first | exact N.zero | exact N.succ N.zero
  refine ⟨f,h.IsFunction_of_values ff (fun x hx => val _ hx ▸ h.pair_mem_product.2 ⟨(has x hx).1,bit_mem x⟩),?_⟩
  intro x hx y hy e
  obtain ⟨same,bits⟩ := h.opair_inj (((val _ hx).symm.trans e).trans (val _ hy))
  change bit x=bit y at bits
  change d x=d y at same
  dsimp [bit] at bits
  rw [← same] at bits
  split_ifs at bits with ex ey ey
  · exact ex.trans ey.symm
  · exact (h.successor_ne_empty _ bits.symm).elim
  · exact (h.successor_ne_empty _ bits).elim
  · exact two _ (has x hx).1 _ hx (has x hx).2 _ hy (same.symm ▸ (has y hy).2) _ (root _ hx).1 (root _ hx).2 ex ey

end NaturalNumbers
end
end Cotorsion.GBC.Wilson
