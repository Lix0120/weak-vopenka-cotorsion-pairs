import WvpCpc.GBC.WilsonBounded

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

def RankGraph (r : M → M → Prop) (D B F : M) := TransitiveSet r D ∧
  (∀ x, r x D → ∃ a, r a B ∧ GraphEntry r F x a) ∧
  ∀ x, r x D → ∀ a, r a B → GraphEntry r F x a → OrdinalIn r a ∧
    (∀ t, r t a → ∃ y, r y x ∧ ∃ b, r b B ∧ GraphEntry r F y b ∧ (r t b ∨ t = b)) ∧
    ∀ y, r y x → ∀ b, r b B → GraphEntry r F y b → r b a

private def rankGraphFormula : BoundedFormula :=
  .conj (.allIn 3 0 (.allIn 4 3 (.mem 4 0))) (.conj
    (.allIn 3 0 (.exIn 4 1 (.entry 2 3 4)))
    (.allIn 3 0 (.allIn 4 1 (.imp (.entry 2 3 4) (.conj (.ordinal 4) (.conj
      (.allIn 5 4 (.exIn 6 3 (.exIn 7 1 (.conj (.entry 2 6 7) (.disj (.mem 5 7) (.eq 5 7))))))
      (.allIn 6 3 (.allIn 7 1 (.imp (.entry 2 6 7) (.mem 7 4))))))))))

private theorem holds_rankGraph (v : ℕ → M) : rankGraphFormula.holds r v ↔ RankGraph r (v 0) (v 1) (v 2) := by
  simp [rankGraphFormula,BoundedFormula.holds,RankGraph,TransitiveSet,Function.update]

namespace RankData
variable (V : RankData h)
theorem rank_graph {D : M} (td : TransitiveSet r D) : ∃ B F, RankGraph r D B F ∧
    ∀ x, r x D → r (V.rank x) B ∧ GraphEntry r F x (V.rank x) := by
  obtain ⟨B,F,hf,ef,_⟩ := V.rank_class.onSet h D
  have ent (x : M) (hx : r x D) : r (V.rank x) B ∧ GraphEntry r F x (V.rank x) := by
    rw [← ef _ hx]; exact ⟨h.value_mem hf hx,h.entry_value hf hx⟩
  refine ⟨B,F,⟨td,fun x hx => ⟨V.rank x,ent x hx⟩,fun x hx a _ ex => ?_⟩,ent⟩
  obtain rfl : a = V.rank x := (hf.2 x hx).unique ex (ent x hx).2
  refine ⟨V.ordinal _,fun t ht => ?_,fun y hy b _ eb => ?_⟩
  · obtain ⟨y,hy,m⟩ := (V.rank_spec x t).1 ht
    exact ⟨y,hy,_,(ent y (td x hx y hy)).1,(ent y (td x hx y hy)).2,m⟩
  · obtain rfl : b = V.rank y := (hf.2 _ (td x hx y hy)).unique eb (ent y (td x hx y hy)).2
    exact V.rank_mem hy

theorem unique_rank {D B F : M} (rg : RankGraph r D B F) {x a : M} (hx : r x D) (ha : r a B) (ea : GraphEntry r F x a) : a = V.rank x := by
  let p : Elementary 1 3 := .ex ((Elementary.mem 0 (Fin.succ (Fin.succ 0))).conj
    ((Elementary.entry (Fin.succ (Fin.succ (Fin.succ 0))) 1 0).conj (.neg (.relation 0 1 0))))
  obtain ⟨S,hS⟩ := h.separate p (fun _ => h.classGraph V.rank) (fun _ => V.rank_class) ![B,F] D
  have ms (z : M) : r z S ↔ r z D ∧ ∃ b, r b B ∧ GraphEntry r F z b ∧ b ≠ V.rank z := by
    rw [hS]
    simp [p,Elementary.realize,h.rel_classGraph]
    intro _; rfl
  by_contra ne
  obtain ⟨y,hy,min⟩ := h.foundation S ⟨x,(ms _).2 ⟨hx,a,ha,ea,ne⟩⟩
  obtain ⟨yd,b,bb,eb,ne⟩ := (ms _).1 hy
  have by' := rg.2.2 y yd b bb eb
  have prior (t : M) (ty : r t y) {s : M} (sb : r s B) (et : GraphEntry r F t s) : s = V.rank t := by
    by_contra n
    exact min t ty ((ms _).2 ⟨rg.1 y yd t ty,s,sb,et,n⟩)
  apply ne (h.extensional _ _ ?_)
  intro t
  rw [V.rank_spec]
  constructor
  · intro tb
    obtain ⟨v,vy,c,cb,ev,m⟩ := by'.2.1 _ tb
    exact ⟨v,vy,prior v vy cb ev ▸ m⟩
  · rintro ⟨v,vy,lv⟩
    obtain ⟨c,cb,ec⟩ := rg.2.1 v (rg.1 y yd v vy)
    have lt := by'.2.2 v vy c cb ec
    rw [prior v vy cb ec] at lt
    exact lv.elim (fun e => by'.1.1 _ lt _ e) (fun e => e ▸ lt)

end RankData
namespace LocalEmbedding
variable {U W f : M} (j : LocalEmbedding h U W f)
include j
theorem entry {F x y : M} (hf : r F U) (hx : r x U) (hy : r y U) :
    GraphEntry r F x y ↔ GraphEntry r (h.value f F) (h.value f x) (h.value f y) :=
  j.bounded (.entry 0 1 2) (fun n => match n with | 0 => (0 : Fin 3) | 1 => 1 | _ => 2) ![F,x,y] (fun i => by fin_cases i <;> assumption)

theorem mem {x y : M} (hx : r x U) (hy : r y U) : r x y ↔ r (h.value f x) (h.value f y) :=
  j.bounded (.mem 0 1) (fun n => if n = 0 then (0 : Fin 2) else 1) ![x,y] (fun i => by fin_cases i <;> assumption)

theorem map_rankGraph {D B F : M} (hd : r D U) (hb : r B U) (hf : r F U) (rg : RankGraph r D B F) :
    RankGraph r (h.value f D) (h.value f B) (h.value f F) := by
  let σ : ℕ → Fin 3 := fun i => match i with | 0 => 0 | 1 => 1 | _ => 2
  let v : Fin 3 → M := ![D,B,F]
  exact (holds_rankGraph _).1 ((j.bounded rankGraphFormula σ v (fun i => by fin_cases i <;> assumption)).1 ((holds_rankGraph _).2 rg))

theorem map_rank (V : RankData h) {D B F : M} (hd : r D U) (hb : r B U) (hf : r F U) (rg : RankGraph r D B F)
    {x : M} (xd : r x D) : V.rank (h.value f x) = h.value f (V.rank x) := by
  obtain ⟨a,ab,ea⟩ := rg.2.1 x xd
  obtain rfl := V.unique_rank rg xd ab ea
  have xu := j.source D hd x xd
  have au := j.source B hb _ ab
  exact (V.unique_rank (j.map_rankGraph hd hb hf rg) ((j.mem xu hd).1 xd) ((j.mem au hb).1 ab) ((j.entry hf xu au).1 ea)).symm

end LocalEmbedding
end Cotorsion.GBC.Wilson
