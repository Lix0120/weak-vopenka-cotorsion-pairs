import WvpCpc.GBC.ForcingBelow

namespace Cotorsion.GBC.Wilson.DirectedSet
open ForcingOrder
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
open scoped Classical

/-- A name for a cofinal set on which the given coloring is bounded by n. -/
structure BoundedName (P : ForcingOrder h) (D c n : M) where
  mem : M → M → Prop
  mem_class : ∀ {p x : M → M}, h.ClassMap p → h.ClassMap x → {v | mem (p v) (x v)} ∈ classes
  mono : ∀ {p q x}, r p P.carrier → r q P.carrier → P.Le q p → mem p x → mem q x
  cofinal : ∀ p, r p P.carrier → ∀ x, r x D → ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ y, r y D ∧ SubsetOf r x y ∧ mem q y
  bounded : ∀ {p x y}, r p P.carrier → r x D → r y D → mem p x → mem p y → SubsetOf r x y →
    SubsetOf r (color (h:=h) c x y) n

namespace BoundedName
variable {P : ForcingOrder h} {D c n : M} (K : BoundedName P D c n)
variable (tri : ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k → Triangle (h:=h) c i j k)

include tri in
private theorem same_color_bound {x y z : M} (mx : r x D) (my : r y D) (mz : r z D)
    (xy : SubsetOf r x y) (yz : SubsetOf r y z) (bound : SubsetOf r (color (h:=h) c y z) n) :
    SubsetOf r (color (h:=h) c x y) n ↔ SubsetOf r (color (h:=h) c x z) n := by
  have t := tri x mx y my z mz xy yz
  exact ⟨fun b j mj => (h.mem_unionPair.1 (t.1 j mj)).elim (b j) (bound j),
    fun b j mj => (h.mem_unionPair.1 (t.2 j mj)).elim (b j) (bound j)⟩

include tri in
private theorem agree {p x y z : M} (dir : Directed (r:=r) D) (mp : r p P.carrier) (mx : r x D)
    (my : r y D) (mz : r z D) (xy : SubsetOf r x y) (xz : SubsetOf r x z) (hy : K.mem p y) (hz : K.mem p z) :
    SubsetOf r (color (h:=h) c x y) n ↔ SubsetOf r (color (h:=h) c x z) n := by
  obtain ⟨v,mv,yv,zv⟩ := dir y my z mz
  obtain ⟨q,mq,qp,w,mw,vw,hw⟩ := K.cofinal p mp v mv
  have yw : SubsetOf r y w := fun t m => vw t (yv t m)
  have zw : SubsetOf r z w := fun t m => vw t (zv t m)
  exact (same_color_bound tri mx my mw xy yw (K.bounded mq my mw (K.mono mp mq qp hy) hw yw)).trans
    (same_color_bound tri mx mz mw xz zw (K.bounded mq mz mw (K.mono mp mq qp hz) hw zw)).symm

/-- Membership in the union of the bounded rows at the members of the named cofinal set. -/
def bit (p x : M) (b : Bool) := (r p P.carrier ∧ r x D) ∧ ∃ y,
  r y D ∧ K.mem p y ∧ SubsetOf r x y ∧ (SubsetOf r (color (h:=h) c x y) n ↔ b=true)

theorem bit_class {p x : M → M} (cp : h.ClassMap p) (cx : h.ClassMap x) (b : Bool) :
    {v | K.bit (p v) (x v) b} ∈ classes := by
  apply h.class_conj (h.class_conj (cp.membership h (h.classMap_const _)) (cx.membership h (h.classMap_const _)))
  apply h.exists_class
  let cX := h.classMap_first.comp h cx
  apply h.class_conj (h.classMap_second.membership h (h.classMap_const D))
  apply h.class_conj (K.mem_class (h.classMap_first.comp h cp) h.classMap_second)
  apply h.class_conj (h.subset_class cX h.classMap_second)
  have cb := h.subset_class ((h.classMap_const c).apply h (cX.pair h h.classMap_second)) (h.classMap_const n)
  cases b
  · simpa only [Bool.false_eq_true,iff_false,Set.compl_setOf,Set.mem_setOf_eq] using h.class_neg cb
  · simpa only [iff_true] using cb

include tri in
def hullName (dir : Directed (r:=r) D) : P.BitName D where
  bit := K.bit
  bit_class := K.bit_class
  mono mp mq qp := fun ⟨⟨_,mx⟩,y,my,mem,xy,hb⟩ => ⟨⟨mq,mx⟩,y,my,K.mono mp mq qp mem,xy,hb⟩
  unique := by
    rintro p x a b ⟨⟨mp,mx⟩,y,my,hy,xy,ha⟩ ⟨_,z,mz,hz,xz,hb⟩
    have eq := ha.symm.trans ((K.agree tri dir mp mx my mz xy xz hy hz).trans hb)
    cases a <;> cases b <;> simp_all
  dense p mp x mx := by
    obtain ⟨q,mq,qp,y,my,xy,hy⟩ := K.cofinal p mp x mx
    exact ⟨q,mq,qp,decide (SubsetOf r (color (h:=h) c x y) n),⟨mq,mx⟩,y,my,hy,xy,by simp⟩

end BoundedName

theorem coloring_descent {P : ForcingOrder h} {D κ c n : M} (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (diag : ∀ x, r x D → color (h:=h) c x x=h.emptySet)
    (tri : ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k → Triangle (h:=h) c i j k)
    (K : BoundedName P D c n) :
    ∃ A, Cofinal (r:=r) D A ∧ ∀ x, r x A → ∀ y, r y A → SubsetOf r x y → SubsetOf r (color (h:=h) c x y) n := by
  let u := K.hullName tri dir
  obtain ⟨p,mp⟩ := P.nonempty
  obtain ⟨q,mq,_,ground⟩ := u.approximation cc (fun s ms A sub size => by
    obtain ⟨v,mv,upperA⟩ := upper A sub size
    obtain ⟨t,mt,ts,y,my,vy,hy⟩ := K.cofinal s ms v mv
    refine ⟨t,mt,ts,fun x mx => ⟨decide (SubsetOf r (color (h:=h) c x y) n),u.forces_of_bit mt ?_⟩⟩
    exact ⟨⟨mt,sub _ mx⟩,y,my,hy,fun j m => vy j (upperA x mx j m),by simp⟩) mp
  obtain ⟨A,mA⟩ := h.separation _ (u.forces_class (h.classMap_const q) h.classMap_id true) D
  refine ⟨A,⟨fun x mx => ((mA x).1 mx).1,?_⟩,?_⟩
  · intro x mx
    obtain ⟨s,ms,sq,y,my,xy,hy⟩ := K.cofinal q mq x mx
    obtain ⟨b,hb⟩ := ground y my
    have v : u.bit s y true := ⟨⟨ms,my⟩,y,my,hy,(fun _ m => m),by
      rw [diag y my]; exact iff_of_true (fun j mj => (h.not_mem_empty j mj).elim) rfl⟩
    exact ⟨y,(mA y).2 ⟨my,(hb s ms sq true v).symm ▸ hb⟩,xy⟩
  · intro x xA y yA xy
    obtain ⟨mx,hx⟩ := (mA x).1 xA
    obtain ⟨my,hy⟩ := (mA y).1 yA
    obtain ⟨s,ms,sq,w,mw,yw,hw⟩ := K.cofinal q mq y my
    have bound (z : M) (mz : r z D) (zw : SubsetOf r z w) (fz : u.Forces q z true) : SubsetOf r (color (h:=h) c z w) n := by
      apply of_decide_eq_true
      exact fz s ms sq _ ⟨⟨ms,mz⟩,w,mw,hw,zw,by simp⟩
    exact (BoundedName.same_color_bound tri mx my mw xy yw (bound y my yw hy)).2 (bound x mx (fun j m => yw j (xy j m)) hx)

end
end Cotorsion.GBC.Wilson.DirectedSet
