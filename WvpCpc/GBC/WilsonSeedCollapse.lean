import WvpCpc.GBC.WilsonSeed

namespace Cotorsion.GBC.Wilson.Term
open FilterOn
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {X Y C D f U V : M}
noncomputable section

local notation "I₀" => h.functions Y X
local notation "T₀" => termSet N X Y V
local notation "K₀" => quotient h I₀ U T₀
local notation "E₀" => quotientRelation h I₀ U T₀

/-- Wilson, Claim 3.9. The Mostowski collapse sends the seed of y to y. -/
theorem collapse_seed {H : PowerHom h N X Y C D f} (u : AssignmentFilter H U)
    (tr : TransitiveSet r X) (ty : TransitiveSet r Y) (xv : SubsetOf r X V)
    {Z c : M} (tz : TransitiveSet r Z) (fc : IsFunction r K₀ Z c)
    (onto : ∀ z, r z Z → ∃ v, r v K₀ ∧ h.value c v = z)
    (mem : ∀ a, r a K₀ → ∀ b, r b K₀ → (r (h.opair a b) E₀ ↔ r (h.value c a) (h.value c b))) :
    ∀ y, r y Y → h.value c (seed N X Y V U y) = y := by
  let s := seed N X Y V U
  have cs := seed_class N X Y V U
  have sm {y : M} (hy : r y Y) : r (s y) K₀ := seed_mem_quotient hy xv
  let Bad := {y | r y Y ∧ h.value c (s y) ≠ y}
  have bc : Bad ∈ classes := h.class_conj (h.classMap_id.membership h (h.classMap_const Y))
    (h.class_neg ((Model.ClassMap.apply h (h.classMap_const c) cs).equalizer h h.classMap_id))
  intro y hy
  by_contra neq
  obtain ⟨t,ht,minimal⟩ := h.class_foundation bc ⟨y,hy,neq⟩
  have mt := ht.1
  apply ht.2
  apply h.extensional
  intro z
  have fix {b : M} (bt : r b t) : h.value c (s b) = b := by
    by_contra ne
    exact minimal _ bt ⟨ty _ mt _ bt,ne⟩
  constructor
  · intro hz
    obtain ⟨a,ha,eq⟩ := onto _ (tz _ (h.value_mem fc (sm mt)) _ hz)
    obtain ⟨b,_,bt,rfl⟩ := (mem_seed u tr xv ha mt).1 ((mem a ha _ (sm mt)).2 (eq.symm ▸ hz))
    exact (eq.symm.trans (fix bt)) ▸ bt
  · intro zt
    have hz := ty _ mt _ zt
    have p := (mem (s z) (sm hz) _ (sm mt)).1 ((mem_seed u tr xv (sm hz) mt).2 ⟨z,hz,zt,rfl⟩)
    exact fix zt ▸ p

theorem stage_contains {H : PowerHom h N X Y C D f} (u : AssignmentFilter H U)
    (xv : SubsetOf r X V) (xV : r X V) {c : M}
    (seeds : ∀ y, r y Y → h.value c (seed N X Y V U y) = y)
    (mem : ∀ a, r a K₀ → ∀ b, r b K₀ → (r (h.opair a b) E₀ ↔ r (h.value c a) (h.value c b))) :
    SubsetOf r Y (h.value c (termClass h I₀ U T₀ (const (h := h) I₀ X))) := by
  intro y hy
  have sy := (mem_termSet N).2 (seedTerm_mem N hy xv)
  have cx := (mem_termSet N).2 (const_term N (X := X) (Y := Y) xV)
  rw [← seeds y hy]
  apply (mem _ (seed_mem_quotient hy xv) _ ((mem_quotient h).2 ⟨_,cx,rfl⟩)).1
  apply (class_mem h u.ultra.toFilterOn sy cx).2
  apply u.ultra.large_of_forall
  intro a ha
  rw [const_value ha,seedTerm_value ha]
  exact h.value_mem (h.mem_functions.1 ha) hy

private theorem word_one_mem {S b z : M} (fb : IsFunction r (h.successor h.emptySet) Y b) (e : h.value b h.emptySet = z) :
    r b (N.words S) ↔ r z S := by
  have one := N.succ N.zero
  have endpt := (h.mem_successor h.emptySet h.emptySet).2 (Or.inl rfl)
  refine ⟨fun m => e ▸ h.value_mem (N.word_of_domain fb m) endpt,fun m => N.mem_words.2 ⟨_,one,h.IsFunction_of_values fb ?_⟩⟩
  intro i hi
  rcases (h.mem_successor _ _).1 hi with rfl | i0
  · exact e.symm ▸ m
  · exact (h.not_mem_empty _ i0).elim

theorem stage_cut {H : PowerHom h N X Y C D f} (u : AssignmentFilter H U)
    (xv : SubsetOf r X V) (cv : r C V) (cx : SubsetOf r C X) {c : M}
    (seeds : ∀ y, r y Y → h.value c (seed N X Y V U y) = y)
    (mem : ∀ a, r a K₀ → ∀ b, r b K₀ → (r (h.opair a b) E₀ ↔ r (h.value c a) (h.value c b))) {y : M} (hy : r y Y) :
    r y (h.value c (termClass h I₀ U T₀ (const (h := h) I₀ C))) ↔ r y D := by
  have zero : IsFunction r h.emptySet Y h.emptySet :=
    ⟨fun x hx => (h.not_mem_empty x hx).elim,fun x hx => (h.not_mem_empty x hx).elim⟩
  obtain ⟨b,fb,_,last⟩ := Word.snoc zero hy
  have p := u.eval_words (N.succ N.zero) fb (N.words_mono cx)
  rw [H.point,word_one_mem fb last] at p
  have sy := (mem_termSet N).2 (seedTerm_mem N hy xv)
  have ct := (mem_termSet N).2 (const_term N (X := X) (Y := Y) cv)
  have l := (mem _ (seed_mem_quotient hy xv) _ ((mem_quotient h).2 ⟨_,ct,rfl⟩)).symm.trans (class_mem h u.ultra.toFilterOn sy ct)
  rw [seeds y hy] at l
  refine l.trans ((Iff.intro ?_ ?_).trans p.symm)
  all_goals intro m; apply u.ultra.large_mono m; intro a ha
  all_goals
    have fa := h.mem_functions.1 ha
    have val : h.value (h.compose b a) h.emptySet = h.value a y :=
      (h.compose_value fb ((h.mem_successor _ _).2 (Or.inl rfl))).trans (congrArg _ last)
    simp only [seedTerm_value ha,const_value ha,word_one_mem (h := h) (N := N) (h.compose_function fb fa) val]
    exact id

end
end Cotorsion.GBC.Wilson.Term
