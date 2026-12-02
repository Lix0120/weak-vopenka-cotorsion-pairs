import WvpCpc.GBC.Histories

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
namespace Model
variable (h : Model r classes) {F : Set M} (hF : F ∈ classes)
variable (total : ∀ t, ∃! y, Rel r F t y)

include h in
theorem value_of_entry {a s i y : M} (ha : OrdinalIn r a) (hs : History r F a s) (hi : r i a)
    (hy : GraphEntry r s i y) : RecValue r F i y := by
  obtain ⟨t,ht,hv⟩ := hs.2.2 i hi y hy
  exact ⟨t,h.restriction_history ha hs hi ht,hv⟩

include h total in
theorem recValue_unique {a : M} (ha : OrdinalIn r a) {y z : M} (hy : RecValue r F a y) (hz : RecValue r F a z) : y = z := by
  obtain ⟨s,hs,hys⟩ := hy
  obtain ⟨t,ht,hzt⟩ := hz
  obtain rfl := h.history_unique (fun u _ _ h₁ h₂ => (total u).unique h₁ h₂) ha hs ht
  exact (total s).unique hys hzt

include h hF in
private theorem recPair_class : ∃ C ∈ classes, ∀ i p, Rel r C i p ↔ ∃ y, p = h.opair i y ∧ RecValue r F i y := by
  let K : Fin 1 → Set M := fun _ => F
  let φ : Elementary 1 1 := Elementary.recPair 0 0
  let v : Fin 0 → M := Fin.elim0
  let C := φ.classOf r K v
  refine ⟨C,h.comprehension _ _ (fun _ => hF) _,fun i p => ?_⟩
  rw [h.rel_iff]
  change φ.realize r K (Fin.cons (h.opair i p) v) ↔ _
  simp only [φ,Elementary.realize_recPair,Fin.cons_zero,h.ordered_iff]
  constructor
  · rintro ⟨a,y,b,e,eb,hy⟩
    obtain ⟨rfl,rfl⟩ := h.opair_inj e
    exact ⟨y,eb,hy⟩
  · exact fun ⟨y,e,hy⟩ => ⟨i,y,p,rfl,e,hy⟩

include h hF total in
theorem history_step (a : M) (ha : OrdinalIn r a) (ih : ∀ i, r i a → ∃ s, History r F i s) : ∃ t, History r F a t := by
  have hv (i : M) (hi : r i a) : ∃! y, RecValue r F i y := by
    obtain ⟨s,hs⟩ := ih i hi
    obtain ⟨y,hy,_⟩ := total s
    exact ⟨y,⟨s,hs,hy⟩,fun _ hz => h.recValue_unique total (ordinal_mem ha hi) hz ⟨s,hs,hy⟩⟩
  obtain ⟨C,hC,hCe⟩ := h.recPair_class hF
  obtain ⟨t,ht⟩ := h.replacement C hC a (by
    intro i hi
    obtain ⟨y,hy,hu⟩ := hv i hi
    refine ⟨h.opair i y,(hCe i _).2 ⟨y,rfl,hy⟩,?_⟩
    intro p hp
    obtain ⟨z,rfl,hz⟩ := (hCe i p).1 hp
    rw [hu _ hz])
  have ht' (p : M) : r p t ↔ ∃ i, r i a ∧ ∃ y, p = h.opair i y ∧ RecValue r F i y := by simp only [ht,hCe]
  have entry (i y : M) : GraphEntry r t i y ↔ r i a ∧ RecValue r F i y := by
    rw [h.graphEntry_iff,ht']
    constructor
    · rintro ⟨j,hj,b,e,hb⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj e
      exact ⟨hj,hb⟩
    · exact fun ⟨hi,hy⟩ => ⟨i,hi,y,rfl,hy⟩
  refine ⟨t,fun p hp => ?_,fun i hi => ?_,fun i hi y hy => ?_⟩
  · obtain ⟨i,hi,y,e,_⟩ := (ht' p).1 hp
    exact ⟨i,hi,y,h.ordered_iff.2 e⟩
  · obtain ⟨y,hy,hu⟩ := hv i hi
    exact ⟨y,(entry _ _).2 ⟨hi,hy⟩,fun z hz => hu z ((entry _ _).1 hz).2⟩
  · obtain ⟨s,hs,hsy⟩ := ((entry i y).1 hy).2
    refine ⟨s,fun p => ⟨?_,?_⟩,hsy⟩
    · intro hp
      obtain ⟨j,hj,b,e⟩ := hs.1 p hp
      exact ⟨(ht' p).2 ⟨j,ha.1 i hi j hj,b,h.ordered_iff.1 e,
        h.value_of_entry (ordinal_mem ha hi) hs hj ⟨p,hp,e⟩⟩,j,hj,b,e⟩
    · rintro ⟨hp,j,hj,b,e⟩
      obtain ⟨c,hc,_⟩ := hs.2.1 j hj
      have vb := ((entry j b).1 ⟨p,hp,e⟩).2
      have vc := h.value_of_entry (ordinal_mem ha hi) hs hj hc
      obtain rfl := h.recValue_unique total (ordinal_mem (ordinal_mem ha hi) hj) vb vc
      exact h.ordered_iff.1 e ▸ h.graphEntry_iff.1 hc

include h hF total in
theorem history_exists (a : M) (ha : OrdinalIn r a) : ∃ s, History r F a s := by
  classical
  by_contra hn
  have bad : ∃ i, r i a ∧ ¬ ∃ t, History r F i t := by
    by_contra! no
    exact hn (h.history_step hF total a ha no)
  let φ : Elementary 1 1 := (Elementary.ex (Elementary.history 0 1 0)).neg
  obtain ⟨d,hd⟩ := h.separate φ (fun _ => F) (fun _ => hF) Fin.elim0 a
  have hd' (i : M) : r i d ↔ r i a ∧ ¬ ∃ t, History r F i t := by simpa [φ] using hd i
  obtain ⟨i,hi,hn⟩ := bad
  obtain ⟨j,hj,least⟩ := h.foundation d ⟨i,(hd' i).2 ⟨hi,hn⟩⟩
  obtain ⟨hja,hbad⟩ := (hd' j).1 hj
  apply hbad
  apply h.history_step hF total j (ordinal_mem ha hja)
  intro k hk
  by_contra no
  exact least k hk ((hd' k).2 ⟨ha.1 j hja k hk,no⟩)

include h hF total in
/-- Set-valued recursion on all ordinals of any GBC model. Each initial segment is a set of pairs. -/
theorem classRecursion : ∃ G ∈ classes,
    (∀ p ∈ G, ∃ a y, OrdinalIn r a ∧ OrderedPair r a y p) ∧
    ∀ a, OrdinalIn r a → (∃! y, Rel r G a y) ∧
      ∃ s, (∀ p, r p s ↔ p ∈ G ∧ InDomain r a p) ∧ ∀ y, Rel r G a y ↔ Rel r F s y := by
  let K : Fin 1 → Set M := fun _ => F
  let φ : Elementary 1 1 := Elementary.recGraph 0 0
  let v : Fin 0 → M := Fin.elim0
  let G := φ.classOf r K v
  have hg (p : M) : p ∈ G ↔ ∃ i y, OrderedPair r i y p ∧ OrdinalIn r i ∧ RecValue r F i y :=
    Elementary.realize_recGraph r K (Fin.cons p v) 0 0
  have he (i y : M) : Rel r G i y ↔ OrdinalIn r i ∧ RecValue r F i y := by
    rw [h.rel_iff,hg]
    constructor
    · rintro ⟨a,b,e,ha,hb⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 e)
      exact ⟨ha,hb⟩
    · exact fun ⟨hi,hy⟩ => ⟨i,y,h.is_opair i y,hi,hy⟩
  refine ⟨G,h.comprehension _ _ (fun _ => hF) _,?_,?_⟩
  · intro p hp
    obtain ⟨a,y,e,ha,_⟩ := (hg p).1 hp
    exact ⟨a,y,ha,e⟩
  · intro a ha
    obtain ⟨s,hs⟩ := h.history_exists hF total a ha
    obtain ⟨y,hy,_⟩ := total s
    refine ⟨⟨y,(he _ _).2 ⟨ha,s,hs,hy⟩,fun z hz => h.recValue_unique total ha ((he _ _).1 hz).2 ⟨s,hs,hy⟩⟩,s,?_,?_⟩
    · intro p
      constructor
      · intro hp
        obtain ⟨i,hi,y,e⟩ := hs.1 p hp
        exact ⟨(hg _).2 ⟨i,y,e,ordinal_mem ha hi,h.value_of_entry ha hs hi ⟨p,hp,e⟩⟩,i,hi,y,e⟩
      · rintro ⟨hp,i,hi,b,e⟩
        obtain ⟨c,hc,_⟩ := hs.2.1 i hi
        have heq := h.recValue_unique total (ordinal_mem ha hi) ((he i b).1 ⟨p,hp,e⟩).2 (h.value_of_entry ha hs hi hc)
        obtain rfl := heq
        exact h.ordered_iff.1 e ▸ h.graphEntry_iff.1 hc
    · intro z
      refine ⟨?_,fun hz => (he _ _).2 ⟨ha,s,hs,hz⟩⟩
      intro hz
      obtain ⟨t,ht,hz'⟩ := ((he _ _).1 hz).2
      obtain rfl := h.history_unique (fun q _ _ e d => (total q).unique e d) ha hs ht
      exact hz'

end Model
end Cotorsion.GBC
