import WvpCpc.GBC.PIDCover

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- Internal unboundedness and the ω₁-guessing property, for a material set U. -/
structure Guessing (N : NaturalNumbers h) (U : M) : Prop where
  internal : ∀ a, SubsetOf r a U → CardLE h a N.set → (∃ b, r b U ∧ SubsetOf r a b) →
    ∃ b, r b U ∧ CardLE h b N.set ∧ SubsetOf r a b
  guess : ∀ a, SubsetOf r a U → (∃ b, r b U ∧ SubsetOf r a b) →
    (∀ b, r b U → CardLE h b N.set → r (h.interSet a b) U) →
    ∃ H, r H U ∧ h.interSet H U=a

/-- The finite list of closure and reflection properties used for a coloring. -/
structure GuessingClosure (N : NaturalNumbers h) (U D c : M) : Prop where
  domain : r D U
  countable : ∀ b, r b U → CardLE h b N.set → SubsetOf r b U
  cut : ∀ b, r b U → r (h.interSet b D) U
  bounds : ∀ b, r b U → SubsetOf r b D → CardLE h b N.set → ∃ e, r e U ∧ r e D ∧ ∀ x, r x b → SubsetOf r x e
  traces : ∀ b, r b U → ∀ e, r e U → r e D → ∀ n, r n N.set → r (h.interSet (colorRow h D c n e) b) U
  cofinal : ∀ H, r H U → SubsetOf r H D → (∀ x, r x D → r x U → ∃ y, r y H ∧ SubsetOf r x y) → Cofinal (r:=r) D H
  bounded : ∀ H, r H U → SubsetOf r H D → ∀ n, r n N.set →
    (∀ x, r x H → r x U → ∀ y, r y H → r y U → SubsetOf r x y → SubsetOf r (color (h:=h) c x y) n) →
    ∀ x, r x H → ∀ y, r y H → SubsetOf r x y → SubsetOf r (color (h:=h) c x y) n

/-- A material guessing model gives a cofinal set with bounded colors. -/
theorem bounded_of_guessing (N : NaturalNumbers h) {D c U t : M} (fc : IsFunction r (h.product D D) N.set c)
    (tri : ∀ i, r i D → ∀ j, r j D → ∀ k, r k D → SubsetOf r i j → SubsetOf r j k → Triangle (h:=h) c i j k)
    (mt : r t D) (above : ∀ x, r x D → r x U → SubsetOf r x t)
    (guess : Guessing N U) (cl : GuessingClosure N U D c) :
    ∃ H, Cofinal (r:=r) D H ∧ ∃ n, r n N.set ∧ ∀ x, r x H → ∀ y, r y H → SubsetOf r x y →
      SubsetOf r (color (h:=h) c x y) n := by
  let E := h.interSet D U
  let row (n : M) := h.interSet (colorRow h D c n t) E
  have er (n : M) {x : M} : r x (row n) ↔ r x (colorRow h D c n t) ∧ r x E := h.mem_interSet
  have inE {x : M} : r x E ↔ r x D ∧ r x U := h.mem_interSet
  have cr : h.ClassMap row := h.classMap_interSet (colorRow_class h.classMap_id (h.classMap_const t)) (h.classMap_const E)
  have ub (a : M) (sub : SubsetOf r a E) (cnt : CardLE h a N.set) : ∃ e, r e E ∧ ∀ x, r x a → SubsetOf r x e := by
    obtain ⟨b,mb,sm,ab⟩ := guess.internal a (fun x m => (inE.1 (sub x m)).2) cnt
      ⟨D,cl.domain,fun x m => (inE.1 (sub x m)).1⟩
    obtain ⟨e,ue,de,le⟩ := cl.bounds _ (cl.cut b mb) (fun _ m => (h.mem_interSet.1 m).2)
      ((CardLE.of_subset (fun _ m => (h.mem_interSet.1 m).1)).trans sm)
    exact ⟨e,inE.2 ⟨de,ue⟩,fun x mx => le x (h.mem_interSet.2 ⟨ab _ mx,(inE.1 (sub x mx)).1⟩)⟩
  obtain ⟨n,mn,cof⟩ := cofinal_member_of_cover N (CardLE.of_subset (X:=N.set) (fun _ m => m)) ub row cr
    (fun n _ x m => (er n|>.1 m).2) (fun x mx => by
      obtain ⟨md,mu⟩ := inE.1 mx
      exact ⟨_,h.value_mem fc (h.pair_mem_product.2 ⟨md,mt⟩),(er _).2
        ⟨mem_colorRow.2 ⟨md,above _ md mu,fun _ m => m⟩,mx⟩⟩)
  have bounds {b : M} (mb : r b U) (sm : CardLE h b N.set) :
      ∃ y, r y (row n) ∧ ∀ x, r x b → r x D → SubsetOf r x y := by
    obtain ⟨e,ue,de,le⟩ := cl.bounds _ (cl.cut b mb) (fun _ m => (h.mem_interSet.1 m).2)
      ((CardLE.of_subset (fun _ m => (h.mem_interSet.1 m).1)).trans sm)
    obtain ⟨y,my,ey⟩ := cof.2 _ (inE.2 ⟨de,ue⟩)
    exact ⟨y,my,fun x mx md z mz => ey z (le x (h.mem_interSet.2 ⟨mx,md⟩) z mz)⟩
  obtain ⟨H,mu,eq⟩ := guess.guess (row n) (fun x mx => (inE.1 ((er n).1 mx).2).2)
    ⟨D,cl.domain,fun x mx => (inE.1 ((er n).1 mx).2).1⟩ (by
      intro b mb sm
      obtain ⟨y,my,le⟩ := bounds mb sm
      obtain ⟨yr,ye⟩ := (er n).1 my
      obtain ⟨yd,yt,ytc⟩ := mem_colorRow.1 yr
      have eq : h.interSet (row n) b=h.interSet (colorRow h D c n y) b := by
        apply h.extensional
        intro x
        simp only [h.mem_interSet]
        apply and_congr_left
        intro mbx
        constructor
        · intro mx
          obtain ⟨xt,xe⟩ := (er n).1 mx
          obtain ⟨xd,_,ct⟩ := mem_colorRow.1 xt
          have xy := le x mbx xd
          exact mem_colorRow.2 ⟨xd,xy,fun z mz => (h.mem_unionPair.1 ((tri x xd y yd t mt xy yt).2 z mz)).elim (ct z) (ytc z)⟩
        · intro mx
          obtain ⟨xd,xy,cy⟩ := mem_colorRow.1 mx
          exact (er n).2 ⟨mem_colorRow.2 ⟨xd,fun z mz => yt z (xy z mz),fun z mz =>
            (h.mem_unionPair.1 ((tri x xd y yd t mt xy yt).1 z mz)).elim (cy z) (ytc z)⟩,inE.2 ⟨xd,cl.countable _ mb sm _ mbx⟩⟩
      rw [eq]
      exact cl.traces b mb y (inE.1 ye).2 yd n mn)
  let A := h.interSet H D
  have ma := cl.cut H mu
  have ad : SubsetOf r A D := fun _ m => (h.mem_interSet.1 m).2
  have same {x : M} (mx : r x U) : r x A ↔ r x (row n) := by
    have equ := fun (z : M) => Iff.of_eq (congrArg (r z) eq)
    exact ⟨fun m => (equ _).1 (h.mem_interSet.2 ⟨(h.mem_interSet.1 m).1,mx⟩),
      fun m => h.mem_interSet.2 ⟨(h.mem_interSet.1 ((equ _).2 m)).1,(inE.1 ((er n).1 m).2).1⟩⟩
  refine ⟨A,cl.cofinal A ma ad ?_,n,mn,cl.bounded A ma ad n mn ?_⟩
  · intro x md ux
    obtain ⟨y,my,xy⟩ := cof.2 _ (inE.2 ⟨md,ux⟩)
    exact ⟨y,(same (inE.1 ((er n).1 my).2).2).2 my,xy⟩
  · intro x mx ux y my uy xy z mz
    obtain ⟨dx,_,xt⟩ := mem_colorRow.1 ((er n).1 ((same ux).1 mx)).1
    obtain ⟨dy,yt,cy⟩ := mem_colorRow.1 ((er n).1 ((same uy).1 my)).1
    exact (h.mem_unionPair.1 ((tri x dx y dy t mt xy yt).2 z mz)).elim (xt z) (cy z)

end
end Cotorsion.GBC.Wilson.DirectedSet
