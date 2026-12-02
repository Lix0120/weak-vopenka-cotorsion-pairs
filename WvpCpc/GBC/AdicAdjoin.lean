import WvpCpc.GBC.AdicIndependence
import WvpCpc.GBC.CardinalBounds

namespace Cotorsion.GBC.InternalPadic
open Wilson InverseSystem.Material InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

private def integerValue (a : M) := h.relationClass (sequences N) (relation N) (h.table h.first h.classMap_first a N.set)
private theorem integerValue_class : h.ClassMap (integerValue N) :=
  h.classMap_relationClass (h.classMap_const _) (h.classMap_const _) (h.classMap_first.table h (h.classMap_const N.set))

def integers := h.classImage (integerValue_class N) (carrier N)

theorem mem_integers {x : M} : r x (integers N) ↔ ∃ a : Element N, (integerHom N a).1=x := by
  rw [integers,h.mem_classImage]
  exact ⟨fun ⟨a,ha,e⟩ => ⟨⟨a,ha⟩,e⟩,fun ⟨a,e⟩ => ⟨a.1,a.2,e⟩⟩

theorem integers_countable : CardLE h (integers N) N.set := by
  have onto : Surjection h (h.product N.set N.set) (carrier N) (h.quotientMap (pairs N) (equivalence N)) := by
    refine ⟨h.quotientMap_function _ _,fun z hz => ?_⟩
    obtain ⟨a,rfl⟩ := InternalInteger.represents N hz
    exact ⟨_,encode_mem N a,h.quotientMap_value (encode_mem N a)⟩
  obtain ⟨g,j,_⟩ := onto.section_injection
  exact (CardLE.image_le (integerValue_class N)).trans ((show CardLE h _ _ from ⟨g,j⟩).trans N.product_injection)

private def plus (p : M) := h.bin (addition N) (h.first p) (h.second p)
private def times (p : M) := h.bin (multiplication N) (h.first p) (h.second p)
private theorem pc : h.ClassMap (plus N) := ((h.classMap_const _).apply h h.classMap_first).apply h h.classMap_second
private theorem tc : h.ClassMap (times N) := ((h.classMap_const _).apply h h.classMap_first).apply h h.classMap_second

private def step (S : M) := h.unionPair S (h.unionPair
  (h.classImage (pc N) (h.product S S)) (h.classImage (tc N) (h.product S S)))

private theorem step_class : h.ClassMap (step N) :=
  let s := h.classMap_product h.classMap_id h.classMap_id
  h.classMap_unionPair h.classMap_id (h.classMap_unionPair (h.classMap_classImage (pc N) s) (h.classMap_classImage (tc N) s))

private theorem in_step {S : M} : SubsetOf r S (step N S) := fun _ hx => h.mem_unionPair.2 (Or.inl hx)

private theorem step_sub {S : M} (sub : SubsetOf r S (completion N)) : SubsetOf r (step N S) (completion N) := by
  intro z hz
  rcases h.mem_unionPair.1 hz with old|op
  · exact sub z old
  · rcases h.mem_unionPair.1 op with add|mul
    · obtain ⟨p,hp,rfl⟩ := (h.mem_classImage _ _ _).1 add
      obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hp
      simpa only [plus,h.first_pair,h.second_pair] using h.bin_mem (addition_function N) (sub _ hx) (sub _ hy)
    · obtain ⟨p,hp,rfl⟩ := (h.mem_classImage _ _ _).1 mul
      obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hp
      simpa only [times,h.first_pair,h.second_pair] using h.bin_mem (multiplication_function N) (sub _ hx) (sub _ hy)

private theorem step_size {κ S : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (sub : CardLE h S κ) :
    CardLE h (step N S) κ :=
  let sq := (sub.prod sub).trans (ModelOps.square_injection h N ok inf)
  CardLE.union_pair N ok inf sub (CardLE.union_pair N ok inf ((CardLE.image_le (pc N)).trans sq) ((CardLE.image_le (tc N)).trans sq))

private theorem stages_exist : ∃ t, IsFunction r N.set (h.functions (h.powerSet (completion N)) (h.powerSet (completion N))) t ∧
    (∀ S, r S (h.powerSet (completion N)) → h.bin t h.emptySet S=h.unionPair S (integers N)) ∧
    ∀ n, r n N.set → ∀ S, r S (h.powerSet (completion N)) → h.bin t (h.successor n) S=step N (h.bin t n S) := by
  let P := h.powerSet (completion N)
  have c := h.classMap_unionPair h.classMap_id (h.classMap_const (integers N))
  obtain ⟨_,f,ff,val,_⟩ := c.onSet h P
  have fn : IsFunction r P P f := h.IsFunction_of_values ff (fun S hS => (h.mem_powerSet _ _).2 (fun x hx => by
    rw [val S hS] at hx
    rcases h.mem_unionPair.1 hx with old|int
    · exact (h.mem_powerSet _ _).1 hS _ old
    · obtain ⟨a,rfl⟩ := (mem_integers N).1 int; exact (integerHom N a).2))
  obtain ⟨t,ft,ez,es⟩ := N.recursion_with_parameter fn (h.classMap_second.comp h (step_class N))
    (fun _ _ s hs => by simpa only [Function.comp_apply,h.second_pair] using (h.mem_powerSet _ _).2 (step_sub N ((h.mem_powerSet _ _).1 hs)))
  exact ⟨t,ft,fun s hs => (ez s hs).trans (val s hs),fun n hn s hs => by simpa only [Function.comp_apply,h.second_pair] using es n hn s hs⟩

private def table := (stages_exist N).choose
private def stage (S n : M) := h.bin (table N) n S
private theorem stage_class {S n : M → M} (cs : h.ClassMap S) (cn : h.ClassMap n) : h.ClassMap (fun p => stage N (S p) (n p)) :=
  ((h.classMap_const _).apply h cn).apply h cs
private theorem stage_mem {S n : M} (s : SubsetOf r S (completion N)) (hn : r n N.set) :
    SubsetOf r (stage N S n) (completion N) := (h.mem_powerSet _ _).1 (h.bin_mem (stages_exist N).choose_spec.1 hn ((h.mem_powerSet _ _).2 s))
private theorem stage_zero {S : M} (s : SubsetOf r S (completion N)) : stage N S h.emptySet=h.unionPair S (integers N) :=
  (stages_exist N).choose_spec.2.1 S ((h.mem_powerSet _ _).2 s)
private theorem stage_succ {S n : M} (s : SubsetOf r S (completion N)) (hn : r n N.set) :
    stage N S (h.successor n)=step N (stage N S n) := (stages_exist N).choose_spec.2.2 _ hn S ((h.mem_powerSet _ _).2 s)

private def seq (S : M) := h.table (fun p => stage N (h.first p) (h.second p)) (stage_class N h.classMap_first h.classMap_second) S N.set
private theorem seq_class : h.ClassMap (seq N) := (stage_class N h.classMap_first h.classMap_second).table h (h.classMap_const N.set)

def adjoin (S : M) := h.unionSet (h.range (seq N S))

theorem adjoin_class : h.ClassMap (adjoin N) := ((seq_class N).comp h h.classMap_range).comp h h.classMap_unionSet

private theorem mem_adjoin {S x : M} : r x (adjoin N S) ↔ ∃ n, r n N.set ∧ r x (stage N S n) := by
  have val (n : M) (hn : r n N.set) : h.value (seq N S) n=stage N S n := by simp only [seq,h.table_val _ _ _ _ hn,h.first_pair,h.second_pair]
  obtain ⟨_,ff,_⟩ := h.table_function (stage_class N h.classMap_first h.classMap_second) S N.set
  change IsFunction r N.set _ (seq N S) at ff
  rw [adjoin,h.mem_unionSet]
  constructor
  · rintro ⟨p,hp,xp⟩
    obtain ⟨n,hn,rfl⟩ := (InternalModule.FreeModule.word_range ff).1 hp
    exact ⟨n,hn,val _ hn ▸ xp⟩
  · rintro ⟨n,hn,xn⟩
    exact ⟨_,(InternalModule.FreeModule.word_range ff).2 ⟨n,hn,val _ hn⟩,xn⟩

theorem adjoin_subset {S : M} (s : SubsetOf r S (completion N)) : SubsetOf r (adjoin N S) (completion N) := by
  intro x hx
  obtain ⟨n,hn,xn⟩ := (mem_adjoin N).1 hx
  exact stage_mem N s hn x xn

theorem subset_adjoin {S : M} (s : SubsetOf r S (completion N)) : SubsetOf r S (adjoin N S) :=
  fun _ hx => (mem_adjoin N).2 ⟨_,N.zero,(stage_zero N s).symm ▸ h.mem_unionPair.2 (Or.inl hx)⟩

theorem integer_mem_adjoin {S : M} (s : SubsetOf r S (completion N)) (a : Element N) : r (integerHom N a).1 (adjoin N S) :=
  (mem_adjoin N).2 ⟨_,N.zero,(stage_zero N s).symm ▸ h.mem_unionPair.2 (Or.inr ((mem_integers N).2 ⟨a,rfl⟩))⟩

theorem adjoin_size {κ S : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (s : SubsetOf r S (completion N)) (le : CardLE h S κ) : CardLE h (adjoin N S) κ := by
  have cf := stage_class N (h.classMap_const S) h.classMap_id
  have cp := CardLE.definable cf (h.classMap_const κ)
  have bound : ∀ n, r n N.set → CardLE h (stage N S n) κ := by
    refine N.induction_class cp ?_ (fun n hn ih => ?_)
    · change CardLE h (stage N S h.emptySet) κ
      rw [stage_zero N s]
      exact CardLE.union_pair N ok inf le ((integers_countable N).trans (CardLE.of_subset inf))
    · change CardLE h (stage N S (h.successor n)) κ
      rw [stage_succ N s hn]
      exact step_size N ok inf ih
  apply CardLE.trans (Y:=h.unionSet (h.classImage cf N.set)) _ (CardLE.indexed_union N cf ok inf (CardLE.of_subset inf) bound)
  apply CardLE.of_subset
  intro x hx
  obtain ⟨n,hn,xn⟩ := (mem_adjoin N).1 hx
  exact (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage cf _ _).2 ⟨n,hn,rfl⟩,xn⟩

private theorem stage_mono {S : M} (s : SubsetOf r S (completion N)) {i j : N.Element} (le : r i.1 j.1 ∨ i=j) :
    SubsetOf r (stage N S i.1) (stage N S j.1) := by
  intro x hx
  have cp := (h.classMap_const x).membership h (stage_class N (h.classMap_const S) h.classMap_id)
  refine N.bounded_induction cp le hx (fun k _ _ old => ?_)
  change r x (stage N S (h.successor k.1))
  rw [stage_succ N s k.2]
  exact in_step N x old

theorem add_mul_mem_adjoin {S : M} (s : SubsetOf r S (completion N)) {x y : Pad N}
    (hx : r x.1 (adjoin N S)) (hy : r y.1 (adjoin N S)) :
    r (x+y).1 (adjoin N S) ∧ r (x*y).1 (adjoin N S) := by
  obtain ⟨i,hi,xi⟩ := (mem_adjoin N).1 hx
  obtain ⟨j,hj,yj⟩ := (mem_adjoin N).1 hy
  have same : ∃ n, r n N.set ∧ r x.1 (stage N S n) ∧ r y.1 (stage N S n) := by
    rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal hi) (Model.ordinal_mem N.ordinal hj) with lt|eq|gt
    · exact ⟨j,hj,stage_mono N s (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) (Or.inl lt) _ xi,yj⟩
    · exact ⟨j,hj,eq ▸ xi,yj⟩
    · exact ⟨i,hi,xi,stage_mono N s (i:=⟨j,hj⟩) (j:=⟨i,hi⟩) (Or.inl gt) _ yj⟩
  obtain ⟨n,hn,xn,yn⟩ := same
  have xy := h.pair_mem_product.2 ⟨xn,yn⟩
  have add : plus N (h.opair x.1 y.1)=(x+y).1 := by simp only [plus,h.first_pair,h.second_pair]; rfl
  have mul : times N (h.opair x.1 y.1)=(x*y).1 := by simp only [times,h.first_pair,h.second_pair]; rfl
  have next (z : M) (hz : r z (step N (stage N S n))) : r z (adjoin N S) :=
    (mem_adjoin N).2 ⟨h.successor n,N.succ hn,(stage_succ N s hn).symm ▸ hz⟩
  exact ⟨next _ (h.mem_unionPair.2 (Or.inr (h.mem_unionPair.2 (Or.inl ((h.mem_classImage _ _ _).2 ⟨_,xy,add⟩))))),
    next _ (h.mem_unionPair.2 (Or.inr (h.mem_unionPair.2 (Or.inr ((h.mem_classImage _ _ _).2 ⟨_,xy,mul⟩)))))⟩

theorem adjoin_minimal {S T : M} (s : SubsetOf r S (completion N)) (st : SubsetOf r S T)
    (int : ∀ a : Element N, r (integerHom N a).1 T)
    (closed : ∀ x y : Pad N, r x.1 T → r y.1 T → r (x+y).1 T ∧ r (x*y).1 T) :
    SubsetOf r (adjoin N S) T := by
  have cp : {n | SubsetOf r (stage N S n) T} ∈ classes := by
    let φ : SetFormula 0 := .allIn 2 (.var 0) (.mem (.var 2) (.var 1))
    have c := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) ![stage N S,fun _ => T]
      (fun i => by fin_cases i; exact stage_class N (h.classMap_const _) h.classMap_id; exact h.classMap_const _)
    simpa [φ,SetFormula.interpret,SetTerm.interpret,SetFormula.allIn,SubsetOf,Function.update] using c
  have all : ∀ n, r n N.set → SubsetOf r (stage N S n) T := by
    refine N.induction_class cp (fun x hx => ?_) (fun n hn ih z hz => ?_)
    · rw [stage_zero N s] at hx
      rcases h.mem_unionPair.1 hx with old|i
      · exact st x old
      · obtain ⟨a,rfl⟩ := (mem_integers N).1 i; exact int a
    · rw [stage_succ N s hn] at hz
      rcases h.mem_unionPair.1 hz with old|op
      · exact ih z old
      rcases h.mem_unionPair.1 op with add|mul
      · obtain ⟨p,hp,rfl⟩ := (h.mem_classImage _ _ _).1 add
        obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hp
        simpa only [plus,h.first_pair,h.second_pair] using (closed ⟨x,stage_mem N s hn _ hx⟩ ⟨y,stage_mem N s hn _ hy⟩ (ih _ hx) (ih _ hy)).1
      · obtain ⟨p,hp,rfl⟩ := (h.mem_classImage _ _ _).1 mul
        obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hp
        simpa only [times,h.first_pair,h.second_pair] using (closed ⟨x,stage_mem N s hn _ hx⟩ ⟨y,stage_mem N s hn _ hy⟩ (ih _ hx) (ih _ hy)).2
  intro z hz
  obtain ⟨n,hn,m⟩ := (mem_adjoin N).1 hz
  exact all n hn z m

end
end Cotorsion.GBC.InternalPadic
