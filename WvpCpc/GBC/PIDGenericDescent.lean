import WvpCpc.GBC.PIDGenericBound

namespace Cotorsion.GBC.ForcingOrder.Generic
open Wilson Wilson.DirectedSet InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (C : P.CheckNames)
noncomputable section

theorem directed_checked {D : M} (dir : Directed (r:=r) D) : Directed (r:=g.member) (g.checked C D) := by
  intro x mx y my
  obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mx
  obtain ⟨j,mj,rfl⟩ := (g.mem_check C).1 my
  obtain ⟨k,mk,ik,jk⟩ := dir i mi j mj
  exact ⟨_,(g.checked_mem C).2 mk,(g.checked_subset C).2 ik,(g.checked_subset C).2 jk⟩

/-- A cofinal set with bounded colors for every coloring in the extension gives a ground bound. -/
theorem bounded_of_extension (N : NaturalNumbers h) (L : NaturalNumbers g.extension_model) {κ D : M}
    (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (boundExt : BoundedSubadditive L (g.checked C D)) : BoundedSubadditive N D := by
  let W := g.extension_model
  let J := g.checked C
  intro c fc diag tri
  have f' : IsFunction g.member (W.product (J D) (J D)) L.set (J c) := by
    rw [← g.checked_omega C N L,← g.checked_product C]
    exact g.checked_function C fc
  have val {i j : M} (mi : r i D) (mj : r j D) :
      color (h:=W) (J c) (J i) (J j)=J (color (h:=h) c i j) := by
    change W.value (J c) (W.opair (g.checked C i) (g.checked C j))=_
    rw [← g.checked_opair C]
    exact g.checked_value C fc (h.pair_mem_product.2 ⟨mi,mj⟩)
  have diag' : ∀ x, g.member x (J D) → color (h:=W) (J c) x x=W.emptySet := by
    intro x mx
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mx
    exact (val mi mi).trans ((congrArg J (diag i mi)).trans (g.checked_empty C))
  have tri' : ∀ x, g.member x (J D) → ∀ y, g.member y (J D) → ∀ z, g.member z (J D) →
      SubsetOf g.member x y → SubsetOf g.member y z → Triangle (h:=W) (J c) x y z := by
    intro x mx y my z mz xy yz
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mx
    obtain ⟨j,mj,rfl⟩ := (g.mem_check C).1 my
    obtain ⟨k,mk,rfl⟩ := (g.mem_check C).1 mz
    have t := tri i mi j mj k mk ((g.checked_subset C).1 xy) ((g.checked_subset C).1 yz)
    change SubsetOf g.member (color (h:=W) (J c) (J i) (J k)) (W.unionPair (color (h:=W) (J c) (J i) (J j)) (color (h:=W) (J c) (J j) (J k))) ∧
      SubsetOf g.member (color (h:=W) (J c) (J i) (J j)) (W.unionPair (color (h:=W) (J c) (J i) (J k)) (color (h:=W) (J c) (J j) (J k)))
    rw [val mi mk,val mi mj,val mj mk]
    exact ⟨(g.checked_unionPair C _ _) ▸ (g.checked_subset C).2 t.1,
      (g.checked_unionPair C _ _) ▸ (g.checked_subset C).2 t.2⟩
  obtain ⟨H,cof,b,mb,bound⟩ := boundExt _ f' diag' tri'
  rw [← g.checked_omega C N L] at mb
  obtain ⟨n,mn,rfl⟩ := (g.mem_check C).1 mb
  obtain ⟨s,es⟩ := Quotient.exists_rep H
  change g.val s=H at es
  have cof' := (realize_cofinalFormula g.member (J D) (J (inclusionPairs h D)) (g.val s)).2 (by
    rw [es]
    intro x mx
    obtain ⟨y,my,xy⟩ := cof.2 x mx
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 mx
    obtain ⟨j,mj,rfl⟩ := (g.mem_check C).1 (cof.1 y my)
    exact ⟨_,(g.checked_mem C).2 mj,my,(g.checked_entry C).2 (h.graphEntry_iff.2
      (mem_inclusionPairs.2 ⟨⟨mi,mj⟩,(g.checked_subset C).1 xy⟩))⟩)
  have bnd' := (realize_boundedFormula g.member (g.val s) (J (boundedPairs h D c n))).2 (by
    rw [es]
    intro x mx y my
    obtain ⟨i,mi,rfl⟩ := (g.mem_check C).1 (cof.1 x mx)
    obtain ⟨j,mj,rfl⟩ := (g.mem_check C).1 (cof.1 y my)
    apply (g.checked_entry C).2 (h.graphEntry_iff.2 (mem_boundedPairs.2 ⟨⟨mi,mj⟩,?_⟩))
    intro ij
    have colors := bound _ mx _ my ((g.checked_subset C).2 ij)
    change SubsetOf g.member (color (h:=W) (J c) (J i) (J j)) (J n) at colors
    rw [val mi mj] at colors
    exact (g.checked_subset C).1 colors)
  let vc := ![C.name D,C.name (inclusionPairs h D),s]
  let vb := ![s,C.name (boundedPairs h D c n)]
  have ec : (fun i => g.val (vc i))=![J D,J (inclusionPairs h D),g.val s] := by funext i; fin_cases i <;> rfl
  have eb : (fun i => g.val (vb i))=![g.val s,J (boundedPairs h D c n)] := by funext i; fin_cases i <;> rfl
  have tc := g.forcing_theorem cofinalFormula vc
  have tb := g.forcing_theorem boundedFormula vb
  rw [ec] at tc
  rw [eb] at tb
  obtain ⟨p,pg,cp⟩ := tc.1 cof'
  obtain ⟨q,qg,bq⟩ := tb.1 bnd'
  obtain ⟨t,tg,tp,tq⟩ := g.dir pg qg
  obtain ⟨A,ca,ba⟩ := P.coloring_descent_of_forces C cc upper dir diag tri (g.typed tg)
    (P.forces_mono _ _ (g.typed pg) (g.typed tg) tp cp) (P.forces_mono _ _ (g.typed qg) (g.typed tg) tq bq)
  exact ⟨A,ca,n,mn,ba⟩

/-- PID in the generic extension gives a cofinal set with bounded colors in the ground model. -/
theorem bounded_of_pid (N : NaturalNumbers h) (L : NaturalNumbers g.extension_model) {κ D : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (big : ¬CardLE g.extension_model (g.checked C κ) L.set)
    (pid : PID L (g.checked C D)) : BoundedSubadditive N D :=
  g.bounded_of_extension C N L cc upper dir (Wilson.DirectedSet.bounded_of_pid L pid
    (g.upper_checked C N L ok inf cc upper big) (g.directed_checked C dir))

end
end Cotorsion.GBC.ForcingOrder.Generic
