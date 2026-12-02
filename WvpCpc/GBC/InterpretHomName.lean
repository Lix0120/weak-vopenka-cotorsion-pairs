import WvpCpc.GBC.RelationalHomName

namespace Cotorsion.GBC.ForcingOrder
open Wilson InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)

structure DirectedIn (G : M) : Prop where
  subset : SubsetOf r G P.carrier
  nonempty : ∃ p, r p G
  directed : ∀ p, r p G → ∀ q, r q G → ∃ u, r u G ∧ P.Le u p ∧ P.Le u q

/-- A directed set of conditions has a common lower bound there for each internal finite word. -/
theorem DirectedIn.lower_word (N : NaturalNumbers h) {G w : M} (d : P.DirectedIn G) (word : r w (N.words G)) :
    ∃ p, r p G ∧ ∀ q, r q (h.range w) → P.Le p q := by
  let R := {w | ∃ p, r p G ∧ ∀ q, r q (h.range w) → P.Le p q}
  have c : R ∈ classes := by
    apply h.exists_class
    apply h.class_conj (h.classMap_second.membership h (h.classMap_const _))
    apply h.all_mem_class (h.classMap_first.comp h h.classMap_range)
    exact ((h.classMap_first.comp h h.classMap_second).pair h h.classMap_second).membership h (h.classMap_const _)
  apply N.word_induction c _ _ word
  · intro b fb
    obtain ⟨p,mp⟩ := d.nonempty
    refine ⟨p,mp,fun q mq => ?_⟩
    obtain ⟨j,mj,_⟩ := (word_range fb).1 mq
    exact (h.not_mem_empty j mj).elim
  · intro n _ b fb ⟨p,mp,lower⟩
    have last := (h.mem_successor n n).2 (Or.inl rfl)
    have mb := h.value_mem fb last
    obtain ⟨u,mu,up,ub⟩ := d.directed p mp _ mb
    refine ⟨u,mu,fun q mq => ?_⟩
    obtain eq | m := (NaturalNumbers.restrict_range_succ fb).1 mq
    · exact eq ▸ ub
    · obtain ⟨i,mi,e⟩ := (word_range fb).1 mq
      exact P.trans _ (d.subset _ mu) _ (d.subset _ mp) _ (d.subset _ (e ▸ h.value_mem fb mi)) up (lower _ m)

end Cotorsion.GBC.ForcingOrder

namespace Cotorsion.GBC.RelationalLanguage.HomName
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {P : ForcingOrder h} {X Y d : M}
noncomputable section

theorem decides_class {d p x y : M → M} (cd : h.ClassMap d) (cp : h.ClassMap p) (cx : h.ClassMap x) (cy : h.ClassMap y) :
    {u | Decides (h := h) (d u) (p u) (x u) (y u)} ∈ classes := ((cp.pair h cx).pair h cy).membership h cd

/-- A directed filter meeting the decision set of each argument gives a material homomorphism. -/
theorem interpretation (n : L.HomName P X Y d) (sx : L.Structure X) {G : M} (filter : P.DirectedIn G)
    (meets : ∀ x, r x (h.first X) → ∃ p, r p G ∧ ∃ y, Decides (h := h) d p x y) :
    ∃ f, L.Hom X Y f ∧ ∀ x, r x (h.first X) → ∀ y, h.value f x = y ↔ ∃ p, r p G ∧ Decides (h := h) d p x y := by
  let C := {u | r (h.first (h.second u)) G ∧ Decides (h := h) d (h.first (h.second u)) (h.first u) (h.second (h.second u))}
  let cp := h.classMap_second.comp h h.classMap_first
  let cy := h.classMap_second.comp h h.classMap_second
  have cc : C ∈ classes := h.class_conj (cp.membership h (h.classMap_const _)) (decides_class (h.classMap_const d) cp h.classMap_first cy)
  obtain ⟨pick,ck,choose⟩ := h.choiceMap cc
  let p (x : M) := h.first (pick x)
  let y (x : M) := h.second (pick x)
  have chosen (x : M) (mx : r x (h.first X)) : r (p x) G ∧ Decides (h := h) d (p x) x (y x) := by
    obtain ⟨q,mq,z,e⟩ := meets x mx
    have witness : Rel r C x (h.opair q z) := by simpa [C,h.rel_iff] using And.intro mq e
    simpa [C,p,y,h.rel_iff] using choose x ⟨_,witness⟩
  obtain ⟨_,f,ff,ev,_⟩ := (ck.comp h h.classMap_second).onSet h (h.first X)
  have val (x : M) (mx : r x (h.first X)) : h.value f x=y x := ev x mx
  have func := h.IsFunction_of_values ff (fun x mx => (val _ mx).symm ▸ (n.parts (chosen x mx).2).2)
  refine ⟨f,⟨func,?_⟩,?_⟩
  · intro s ms t mt
    have ft := sx.tuples _ ms _ mt
    obtain ⟨_,w,fw,atw,_⟩ := (((h.classMap_const t).apply h h.classMap_id).comp h (ck.comp h h.classMap_first)).onSet h (h.value L.arity s)
    have which (i : M) (mi : r i (h.value L.arity s)) : h.value w i = p (h.value t i) := atw i mi
    have fwg := h.IsFunction_of_values fw (fun i mi => (which i mi).symm ▸ (chosen _ (h.value_mem ft mi)).1)
    obtain ⟨u,mu,lower⟩ := ForcingOrder.DirectedIn.lower_word P N filter (N.mem_words.2 ⟨_,h.value_mem L.function ms,fwg⟩)
    apply n.preserve u (filter.subset _ mu) s ms t mt _ (h.compose_function ft func)
    intro i mi
    let x := h.value t i
    have mx : r x (h.first X) := h.value_mem ft mi
    have atP : h.value w i=p x := atw i mi
    have here := n.mono _ (filter.subset _ (chosen x mx).1) u (filter.subset _ mu)
      (lower _ ((InternalModule.FreeModule.word_range fwg).2 ⟨i,mi,atP⟩)) x _ (chosen x mx).2
    rw [h.compose_value ft mi,val _ mx]
    exact here
  · intro x mx v
    constructor
    · intro eq
      exact ⟨p x,(chosen x mx).1,((val x mx).symm.trans eq) ▸ (chosen x mx).2⟩
    · rintro ⟨q,mq,decision⟩
      have ch := chosen x mx
      obtain ⟨u,mu,up,uq⟩ := filter.directed _ ch.1 q mq
      exact (val x mx).trans (n.unique u x (y x) v (n.mono _ (filter.subset _ ch.1) u (filter.subset _ mu) up x _ ch.2)
        (n.mono q (filter.subset _ mq) u (filter.subset _ mu) uq x v decision))

end
end Cotorsion.GBC.RelationalLanguage.HomName
