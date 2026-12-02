import WvpCpc.GBC.OpenGame

namespace Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D B : M} (T : InverseSystems h D B) (b : M)
noncomputable section

private theorem position_class : {p | r (h.second p) (T.obj b (h.first p))} ∈ classes :=
  h.classMap_second.membership h (T.obj_class (h.classMap_const b) h.classMap_first)

def positions := (h.separation _ (T.position_class b)
  (h.product D (h.unionSet (h.classImage (T.obj_class (h.classMap_const b) h.classMap_id) D)))).choose

private theorem position_spec (p : M) : r p (T.positions b) ↔
    r p (h.product D (h.unionSet (h.classImage (T.obj_class (h.classMap_const b) h.classMap_id) D))) ∧ r (h.second p) (T.obj b (h.first p)) :=
  (h.separation _ (T.position_class b) _).choose_spec p

theorem pair_mem_positions {i x : M} : r (h.opair i x) (T.positions b) ↔ r i D ∧ r x (T.obj b i) := by
  rw [T.position_spec,h.pair_mem_product,h.first_pair,h.second_pair]
  refine ⟨fun m => ⟨m.1.1,m.2⟩,fun ⟨mi,mx⟩ => ⟨⟨mi,?_⟩,mx⟩⟩
  exact (h.mem_unionSet _ _).2 ⟨T.obj b i,(h.mem_classImage _ _ _).2 ⟨i,mi,rfl⟩,mx⟩

theorem position_parts {p : M} (mp : r p (T.positions b)) :
    p=h.opair (h.first p) (h.second p) ∧ r (h.first p) D ∧ r (h.second p) (T.obj b (h.first p)) := by
  obtain ⟨pair,mx⟩ := (T.position_spec _ _).1 mp
  obtain ⟨i,mi,x,_,rfl⟩ := h.mem_product.1 pair
  simp only [h.first_pair,h.second_pair] at mx ⊢
  exact ⟨trivial,mi,mx⟩

private theorem reply_class : {t | h.first (h.second t)=h.second (h.first t) ∧
    T.res b (h.first (h.first (h.first t))) (h.second (h.first t)) (h.second (h.second t)) = h.second (h.first (h.first t))} ∈ classes := by
  let prev := h.classMap_first.comp h h.classMap_first
  let j := h.classMap_first.comp h h.classMap_second
  let y := h.classMap_second.comp h h.classMap_second
  exact h.class_conj ((h.classMap_second.comp h h.classMap_first).equalizer h j)
    ((T.res_class (h.classMap_const b) (prev.comp h h.classMap_first) j y).equalizer h (prev.comp h h.classMap_second))

/-- The game of compatible lifts, with positions (i,x), challenges j≥i and replies (j,y) with y|i=x. -/
def game : OpenGame h where
  positions := T.positions b
  moves p := cone (h := h) D (h.first p)
  moves_class := h.classMap_first.comp h (cone_class D)
  replies p j := h.classSection (T.reply_class b) (h.opair p j) (T.positions b)
  replies_class cp cj := h.classMap_classSection _ (cp.pair h cj) (h.classMap_const _)
  inside _ _ _ _ _ m := (h.mem_classSection _).1 m |>.1

theorem mem_replies {i x j p : M} : r p ((T.game b).replies (h.opair i x) j) ↔
    ∃ y, p=h.opair j y ∧ r j D ∧ r y (T.obj b j) ∧ T.res b i j y=x := by
  change r p (h.classSection (T.reply_class b) (h.opair (h.opair i x) j) (T.positions b)) ↔ _
  simp only [h.mem_classSection,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  constructor
  · rintro ⟨mp,e,eq⟩
    obtain ⟨repr,mj,my⟩ := T.position_parts b mp
    exact ⟨_,repr.trans (congrArg (fun j => h.opair j (h.second p)) e),e ▸ mj,e ▸ my,eq⟩
  · rintro ⟨y,rfl,mj,my,e⟩
    exact ⟨(T.pair_mem_positions b).2 ⟨mj,my⟩,h.first_pair ..,by simpa only [h.second_pair] using e⟩

def Wins (i x : M) := r (h.opair i x) (T.game b).winning

theorem wins_class {i x : M → M} (ci : h.ClassMap i) (cx : h.ClassMap x) : {p | T.Wins b (i p) (x p)} ∈ classes :=
  (ci.pair h cx).membership h (h.classMap_const _)

theorem wins_iff {i x : M} : T.Wins b i x ↔ (r i D ∧ r x (T.obj b i)) ∧
    ∀ j, r j D → SubsetOf r i j → ∃ y, r y (T.obj b j) ∧ T.res b i j y=x ∧ T.Wins b j y := by
  rw [Wins,(T.game b).winning_iff]
  change r (h.opair i x) (T.positions b) ∧ (∀ j, r j (cone (h := h) D (h.first (h.opair i x))) → _) ↔ _
  rw [T.pair_mem_positions,h.first_pair]
  apply and_congr_right
  intro _
  constructor
  · intro next j mj ij
    obtain ⟨p,mp,w⟩ := next j (mem_cone.2 ⟨mj,ij⟩)
    obtain ⟨y,rfl,_,my,eq⟩ := (T.mem_replies b).1 mp
    exact ⟨y,my,eq,w⟩
  · intro next j legal
    obtain ⟨mj,ij⟩ := mem_cone.1 legal
    obtain ⟨y,my,e,w⟩ := next j mj ij
    exact ⟨_,(T.mem_replies b).2 ⟨y,rfl,mj,my,e⟩,w⟩

theorem losing_challenge {i x : M} (mi : r i D) (mx : r x (T.obj b i)) (lose : ¬T.Wins b i x) :
    ∃ j, r j D ∧ SubsetOf r i j ∧ ∀ y, r y (T.obj b j) → T.res b i j y=x →
      ¬T.Wins b j y ∧ r ((T.game b).rank (h.opair j y)) ((T.game b).rank (h.opair i x)) := by
  obtain ⟨_,j,mj,all⟩ := (T.game b).losing_move ((T.pair_mem_positions b).2 ⟨mi,mx⟩) lose
  change r j (cone (h := h) D (h.first (h.opair i x))) at mj
  rw [h.first_pair] at mj
  obtain ⟨mem,ij⟩ := mem_cone.1 mj
  exact ⟨j,mem,ij,fun y my e => all _ ((T.mem_replies b).2 ⟨y,rfl,mem,my,e⟩)⟩

end
end Cotorsion.GBC.Wilson.DirectedSet.InverseSystems
