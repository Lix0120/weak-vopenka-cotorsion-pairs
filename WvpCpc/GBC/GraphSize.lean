import WvpCpc.GBC.WilsonRepresentatives
import WvpCpc.GBC.WilsonOrdinals
import WvpCpc.GBC.WilsonFinite

namespace Cotorsion.GBC
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

def graphsOnSubsets (X : M) := h.product (h.powerSet X) (h.powerSet (h.product X X))

/-- An injection of the vertices into X gives an isomorphic graph on a subset of X. -/
theorem graph_on_subset {G X f : M} (graph : IsGraph r G) (inj : Injection h (h.first G) X f) :
    ∃ K, r K (graphsOnSubsets h X) ∧ IsGraph r K ∧ ∃ p q,
      IsGraphHom r G K p ∧ IsGraphHom r K G q ∧
      (∀ x, r x (h.first G) → h.value q (h.value p x) = x) ∧
      ∀ y, r y (h.first K) → h.value p (h.value q y) = y := by
  obtain ⟨A,E,eq,edge⟩ := graph
  obtain rfl := h.ordered_iff.1 eq
  simp only [h.first_pair] at inj ⊢
  let F := h.value f
  have cf : h.ClassMap F := (h.classMap_const f).apply h h.classMap_id
  let B := h.classImage cf A
  let c := (h.classMap_first.comp h cf).pair h (h.classMap_second.comp h cf)
  let D := h.classImage c E
  have bf (x : M) (hx : r x A) : r (F x) B := (h.mem_classImage cf _ _).2 ⟨x,hx,rfl⟩
  have sub : SubsetOf r B X := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (h.mem_classImage cf _ _).1 hy
    exact h.value_mem inj.func hx
  have edges {t : M} : r t D ↔ ∃ x y, r x A ∧ r y A ∧ r (h.opair x y) E ∧ t = h.opair (F x) (F y) := by
    constructor
    · intro ht
      obtain ⟨p,hp,rfl⟩ := (h.mem_classImage c _ _).1 ht
      obtain ⟨x,y,hx,hy,ep⟩ := edge p hp
      obtain rfl := h.ordered_iff.1 ep
      exact ⟨x,y,hx,hy,hp,by simp⟩
    · rintro ⟨x,y,_,_,xy,rfl⟩
      exact (h.mem_classImage c _ _).2 ⟨h.opair x y,xy,by simp⟩
  have graphD : GraphOn r B D := by
    intro p hp
    obtain ⟨x,y,hx,hy,_,rfl⟩ := edges.1 hp
    exact ⟨_,_,bf x hx,bf y hy,h.ordered_iff.2 rfl⟩
  have dsub : SubsetOf r D (h.product X X) := by
    intro p hp
    obtain ⟨x,y,hx,hy,ep⟩ := graphD p hp
    exact h.ordered_iff.1 ep ▸ h.pair_mem_product.2 ⟨sub x hx,sub y hy⟩
  obtain ⟨U,cu,inv⟩ := ModelOps.partial_inverse h cf A
  obtain ⟨_,q,q₀,eqv,_⟩ := cu.onSet h B
  have back (y : M) (hy : r y B) := inv y ((h.mem_classImage cf _ _).1 hy)
  have qf := h.IsFunction_of_values q₀ (fun y hy => eqv y hy ▸ (back y hy).1)
  have left (x : M) (hx : r x A) : h.value q (F x) = x := by
    rw [eqv _ (bf x hx)]
    exact inj.inj _ (back _ (bf x hx)).1 x hx (back _ (bf x hx)).2
  have right (y : M) (hy : r y B) : F (h.value q y) = y := (congrArg F (eqv y hy)).trans (back y hy).2
  have pf := h.IsFunction_of_values inj.func bf
  refine ⟨h.opair B D,h.pair_mem_product.2 ⟨(h.mem_powerSet _ _).2 sub,(h.mem_powerSet _ _).2 dsub⟩,
    ⟨B,D,h.ordered_iff.2 rfl,graphD⟩,f,q,?_,?_,left,by simpa only [h.first_pair] using right⟩
  · refine ⟨A,E,B,D,h.ordered_iff.2 rfl,h.ordered_iff.2 rfl,pf,?_⟩
    intro x y z t xy xz yt
    obtain ⟨x',y',hx,hy,e⟩ := edge _ (h.graphEntry_iff.1 xy)
    obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 e)
    exact h.graphEntry_iff.2 (edges.2 ⟨x,y,hx,hy,h.graphEntry_iff.1 xy,
      congrArg₂ h.opair (h.value_eq_of_entry pf hx xz).symm (h.value_eq_of_entry pf hy yt).symm⟩)
  · refine ⟨B,D,A,E,h.ordered_iff.2 rfl,h.ordered_iff.2 rfl,qf,?_⟩
    intro x y z t xy xz yt
    obtain ⟨a,b,ha,hb,ab,e⟩ := edges.1 (h.graphEntry_iff.1 xy)
    obtain ⟨rfl,rfl⟩ := h.opair_inj e
    have az := (h.value_eq_of_entry qf (bf a ha) xz).symm.trans (left a ha)
    have bt := (h.value_eq_of_entry qf (bf b hb) yt).symm.trans (left b hb)
    exact az.symm ▸ bt.symm ▸ h.graphEntry_iff.2 ab

def HomEquivalent (r : M → M → Prop) (G K : M) :=
  (∃ p, IsGraphHom r G K p) ∧ ∃ q, IsGraphHom r K G q

private theorem homEquivalent_class {g k : M → M} (cg : h.ClassMap g) (ck : h.ClassMap k) :
    {z | HomEquivalent r (g z) (k z)} ∈ classes := by
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := .conj (.ex 2 (GraphFormula.hom.call [v 0,v 1,v 2]))
    (.ex 2 (GraphFormula.hom.call [v 1,v 0,v 2]))
  let w : Fin 2 → M → M := ![g,k]
  have cls := h.formula_class p (K := Fin.elim0) (fun i => i.elim0) w (fun i => by fin_cases i <;> assumption)
  convert cls using 1
  ext z
  simp [HomEquivalent,p,v,w,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,Function.update]

/-- For every set of graph codes, an ordinal bounds the stages homomorphically equivalent to a graph in the set. -/
theorem graph_indices_bound {g : M → M} (cg : h.ClassMap g)
    (distinct : ∀ i, OrdinalIn r i → ∀ j, OrdinalIn r j → ∀ K,
      HomEquivalent r (g i) K → HomEquivalent r (g j) K → i = j) :
    ∃ b : M → M, h.ClassMap b ∧ ∀ S, OrdinalIn r (b S) ∧
      ∀ i, OrdinalIn r i → ∀ K, r K S → HomEquivalent r (g i) K → r i (b S) := by
  let C := {z | OrdinalIn r (h.second z) ∧ HomEquivalent r (g (h.second z)) (h.first z)}
  have cC : C ∈ classes := h.class_conj (h.classMap_second.preimage h h.ordinalClass_mem)
    (homEquivalent_class h (h.classMap_second.comp h cg) h.classMap_first)
  have rel (K i : M) : Rel r C K i ↔ OrdinalIn r i ∧ HomEquivalent r (g i) K := by
    simp [h.rel_iff,C]
  obtain ⟨f,cf,pick⟩ := h.choiceMap cC
  refine ⟨fun S => h.ordinalBound (h.classImage cf S),
    (h.classMap_classImage cf h.classMap_id).comp h h.classMap_ordinalBound,fun S => ⟨h.ordinalBound_ordinal _,?_⟩⟩
  intro i oi K ks e
  have fi := (rel _ _).1 (pick K ⟨i,(rel _ _).2 ⟨oi,e⟩⟩)
  exact h.lt_ordinalBound oi ((h.mem_classImage cf _ _).2 ⟨K,ks,distinct _ fi.1 i oi K fi.2 e⟩)

theorem graph_size_eventually_gt {g : M → M} (cg : h.ClassMap g) (graph : ∀ i, OrdinalIn r i → IsGraph r (g i))
    (distinct : ∀ i, OrdinalIn r i → ∀ j, OrdinalIn r j → ∀ K,
      HomEquivalent r (g i) K → HomEquivalent r (g j) K → i = j) (X : M) :
    ∃ b, OrdinalIn r b ∧ ∀ i, OrdinalIn r i → (r b i ∨ b = i) → ∀ f, ¬ Injection h (h.first (g i)) X f := by
  obtain ⟨bound,_,spec⟩ := graph_indices_bound h cg distinct
  let S := graphsOnSubsets h X
  let b := bound S
  obtain ⟨ob,above⟩ := spec S
  refine ⟨b,ob,?_⟩
  intro i oi bi f inj
  obtain ⟨K,ks,_,p,q,pf,qf,_⟩ := graph_on_subset h (graph i oi) inj
  have ib := above i oi K ks ⟨⟨p,pf⟩,q,qf⟩
  exact h.mem_irrefl i (((h.ordinal_subset ob oi).2 bi) i ib)

end
end Cotorsion.GBC
