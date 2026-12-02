import WvpCpc.GBC.Choice
import WvpCpc.GBC.Foundation

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
namespace Model
variable (h : Model r classes)

include h in
theorem hierarchy_index {H : Set M} (hier : CumulativeHierarchy r H) {a v : M} (hv : Rel r H a v) : OrdinalIn r a := by
  obtain ⟨i,y,hi,he⟩ := hier.domain (h.opair a v) ((h.rel_iff _).1 hv)
  exact (h.opair_inj (h.ordered_iff.1 he)).1 ▸ hi

include h in
theorem firstLevel_exists {F H : Set M} (hF : F ∈ classes) (hH : H ∈ classes) (x : M)
    (ne : ∃ i v, Rel r H i v ∧ MeetsFiber r F x v) : ∃ i v, FirstLevel r F H x i v := by
  let K : Fin 2 → Set M := ![F,H]
  let φ : Elementary 2 2 := Elementary.ex ((Elementary.relation 1 1 0).conj (Elementary.meetsFiber 0 (Fin.succ (Fin.succ 0)) 0))
  let C := φ.classOf r K ![x]
  have hK (i : Fin 2) : K i ∈ classes := by fin_cases i <;> first | exact hF | exact hH
  have he (i : M) : i ∈ C ↔ ∃ v, Rel r H i v ∧ MeetsFiber r F x v := by
    change φ.realize r K (Fin.cons i ![x]) ↔ _
    simp only [φ,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_relation,Elementary.realize_meetsFiber,
      Fin.cons_succ,Fin.cons_zero,Matrix.cons_val_zero,K,Matrix.cons_val_one]
    rfl
  obtain ⟨i,v,hi,hv⟩ := ne
  obtain ⟨a,ha,hm⟩ := h.class_foundation (h.comprehension φ K hK ![x]) ⟨i,(he i).2 ⟨v,hi,hv⟩⟩
  obtain ⟨w,hw,meets⟩ := (he a).1 ha
  exact ⟨a,w,hw,meets,fun j hj t ht mt => hm j hj ((he j).2 ⟨t,ht,mt⟩)⟩

include h in
theorem firstLevel_unique {F H : Set M} (hier : CumulativeHierarchy r H) {x i j v w : M}
    (hi : FirstLevel r F H x i v) (hj : FirstLevel r F H x j w) : i = j ∧ v = w := by
  have oi := h.hierarchy_index hier hi.1
  have oj := h.hierarchy_index hier hj.1
  rcases h.ordinal_trichotomy oi oj with hl | rfl | hg
  · exact (hj.2.2 i hl v hi.1 hi.2.1).elim
  · exact ⟨rfl,(hier.total _ oi).unique hi.1 hj.1⟩
  · exact (hi.2.2 j hg w hj.1 hj.2.1).elim

include h in
private theorem identity_class : ∃ I ∈ classes, ∀ x y, Rel r I x y ↔ x = y := by
  let φ : Elementary 0 1 := Elementary.ex (Elementary.ordered 0 0 1)
  let C := φ.classOf r Fin.elim0 Fin.elim0
  refine ⟨C,h.comprehension _ _ (fun i => Fin.elim0 i) _,fun x y => ?_⟩
  rw [h.rel_iff]
  change φ.realize r Fin.elim0 (Fin.cons (h.opair x y) Fin.elim0) ↔ _
  simp only [φ,Elementary.realize_ex,Elementary.realize_ordered,Fin.cons_zero,Fin.cons_one,h.ordered_iff]
  exact ⟨fun ⟨i,he⟩ => (h.opair_inj he).1.trans (h.opair_inj he).2.symm,fun e => ⟨x,e ▸ rfl⟩⟩

include h in
private theorem firstRank_class {I H : Set M} (hI : I ∈ classes) (hH : H ∈ classes) :
    ∃ D ∈ classes, ∀ x i, Rel r D x i ↔ ∃ v, FirstLevel r I H x i v := by
  let K : Fin 2 → Set M := ![I,H]
  let φ : Elementary 2 1 := Elementary.ex (Elementary.ex ((Elementary.ordered 1 0 (Fin.succ (Fin.succ 0))).conj
    (Elementary.ex (Elementary.firstLevel 0 1 (Fin.succ (Fin.succ 0)) 1 0))))
  let D := φ.classOf r K Fin.elim0
  have hK (i : Fin 2) : K i ∈ classes := by fin_cases i <;> first | exact hI | exact hH
  refine ⟨D,h.comprehension _ _ hK _,fun x i => ?_⟩
  rw [h.rel_iff]
  change φ.realize r K (Fin.cons (h.opair x i) Fin.elim0) ↔ _
  simp only [φ,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_ordered,Elementary.realize_firstLevel,
    Fin.cons_succ,Fin.cons_zero,Matrix.cons_val_zero,Matrix.cons_val_one,K,h.ordered_iff]
  exact ⟨fun ⟨a,k,he,hv⟩ => (h.opair_inj he).1 ▸ (h.opair_inj he).2 ▸ hv,fun hv => ⟨x,i,rfl,hv⟩⟩

include h in
/-- Every set in an arbitrary GBC model is in a level of the cumulative hierarchy. -/
theorem hierarchy_covers {H : Set M} (hH : H ∈ classes) (hier : CumulativeHierarchy r H) (a : M) :
    ∃ i v, Rel r H i v ∧ r a v := by
  classical
  let φ : Elementary 1 1 := (Elementary.ex (Elementary.ex ((Elementary.relation 0 1 0).conj
    (Elementary.mem (Fin.succ (Fin.succ 0)) 0)))).neg
  let C := φ.classOf r (fun _ => H) Fin.elim0
  have hC (x : M) : x ∈ C ↔ ¬ ∃ i v, Rel r H i v ∧ r x v := by
    change φ.realize r _ (Fin.cons x Fin.elim0) ↔ _
    simp only [φ,Elementary.realize_neg,Elementary.realize_ex,Elementary.realize_conj,Elementary.realize_relation,
      Elementary.realize,Fin.cons_succ,Fin.cons_zero]
    rfl
  by_contra bad
  obtain ⟨x,hx,minimal⟩ := h.class_foundation (h.comprehension φ _ (fun _ => hH) _) ⟨a,(hC a).2 bad⟩
  obtain ⟨I,hI,id⟩ := h.identity_class
  obtain ⟨D,hD,hd⟩ := h.firstRank_class hI hH
  obtain ⟨b,hb⟩ := h.replacement D hD x (by
    intro y hy
    obtain ⟨i,v,hiv,hyv⟩ := not_not.1 (fun hn => minimal y hy ((hC y).2 hn))
    obtain ⟨j,w,hj⟩ := h.firstLevel_exists hI hH y ⟨i,v,hiv,y,hyv,(id y y).2 rfl⟩
    refine ⟨j,(hd y j).2 ⟨w,hj⟩,?_⟩
    intro k hk
    obtain ⟨v',hv'⟩ := (hd _ _).1 hk
    exact (h.firstLevel_unique hier hv' hj).1)
  have ob (i : M) (hi : r i b) : OrdinalIn r i := by
    obtain ⟨y,_,hy⟩ := (hb i).1 hi
    obtain ⟨v,hv⟩ := (hd _ _).1 hy
    exact h.hierarchy_index hier hv.1
  let j := h.successor (h.unionSet b)
  have oj : OrdinalIn r j := h.successor_ordinal (h.union_ordinal ob)
  obtain ⟨v,hv,_⟩ := hier.total j oj
  have sub : SubsetOf r x v := by
    intro y hy
    obtain ⟨i,w,hi,hyw⟩ := not_not.1 (fun hn => minimal y hy ((hC y).2 hn))
    obtain ⟨k,t,hkt⟩ := h.firstLevel_exists hI hH y ⟨i,w,hi,y,hyw,(id y y).2 rfl⟩
    have hkb := (hb k).2 ⟨y,hy,(hd _ _).2 ⟨t,hkt⟩⟩
    have ok := ob k hkb
    have ksub : SubsetOf r k (h.unionSet b) := fun z hz => (h.mem_unionSet _ _).2 ⟨k,hkb,hz⟩
    have hkj : r k j := (h.mem_successor _ _).2 (Or.symm ((h.ordinal_subset ok (h.union_ordinal ob)).1 ksub))
    obtain ⟨y',hy',eq⟩ := hkt.2.1
    obtain rfl := (id y y').1 eq
    obtain ⟨l,hl,q,hq,hs⟩ := (hier.step k ok t hkt.1 y).1 hy'
    exact (hier.step j oj v hv y).2 ⟨l,oj.1 k hkj l hl,q,hq,hs⟩
  obtain ⟨w,hw,_⟩ := hier.total _ (h.successor_ordinal oj)
  exact (hC x).1 hx ⟨_,w,hw,(hier.step _ (h.successor_ordinal oj) w hw x).2 ⟨j,(h.mem_successor _ _).2 (Or.inl rfl),v,hv,sub⟩⟩

include h in
/-- The class uniformization theorem of GBC for arbitrary internal class relations. -/
theorem class_uniformization {F : Set M} (hf : F ∈ classes) : ∃ G ∈ classes, G ⊆ F ∧
    ∀ x, (∃ y, Rel r F x y) → ∃! y, Rel r G x y := by
  obtain ⟨H,hH,hier⟩ := h.cumulativeHierarchy
  apply h.uniformize_of_firstLevel hf hH
  · rintro x ⟨y,hy⟩
    obtain ⟨i,v,hi,hv⟩ := h.hierarchy_covers hH hier y
    exact h.firstLevel_exists hf hH x ⟨i,v,hi,y,hv,hy⟩
  · exact fun _ _ _ _ _ ha hb => (h.firstLevel_unique hier ha hb).2

include h in
/-- Ordinal recursion for a total class relation. The possible next values may form a proper class. -/
theorem ordinal_dependent_choice {F : Set M} (hf : F ∈ classes) (next : ∀ s, ∃ y, Rel r F s y) :
    ∃ G ∈ classes, (∀ p ∈ G, ∃ a y, OrdinalIn r a ∧ OrderedPair r a y p) ∧
      ∀ a, OrdinalIn r a → (∃! y, Rel r G a y) ∧
        ∃ s, (∀ p, r p s ↔ p ∈ G ∧ InDomain r a p) ∧ ∀ y, Rel r G a y → Rel r F s y := by
  obtain ⟨D,hD,sub,choose⟩ := h.class_uniformization hf
  obtain ⟨G,hG,dom,rec⟩ := h.classRecursion hD (fun s => choose s (next s))
  refine ⟨G,hG,dom,fun a ha => ?_⟩
  obtain ⟨u,s,hs,he⟩ := rec a ha
  exact ⟨u,s,hs,fun y hy => by obtain ⟨p,hp,e⟩ := (he y).1 hy; exact ⟨p,sub hp,e⟩⟩

end Model
end Cotorsion.GBC
