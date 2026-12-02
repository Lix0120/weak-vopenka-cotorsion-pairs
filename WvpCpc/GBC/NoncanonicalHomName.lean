import WvpCpc.GBC.GenericReverseSystem
import WvpCpc.GBC.WilsonOrdinals

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N}
noncomputable section

namespace HomName

/-- Precomposition of a homomorphism name with a ground homomorphism. -/
theorem precompose {P : ForcingOrder h} {X Y Z f d : M} (n : L.HomName P Y Z d) (sx : L.Structure X)
    (F : L.Hom X Y f) : ∃ e, L.HomName P X Z e ∧ ∀ p x y, r x (h.first X) →
    (Decides (h:=h) e p x y ↔ Decides (h:=h) d p (h.value f x) y) := by
  let A (p x y : M) := Decides (h:=h) d p (h.value f x) y
  have ca : {t | A (h.first (h.first t)) (h.second (h.first t)) (h.second t)} ∈ classes :=
    (((h.classMap_first.comp h h.classMap_first).pair h
      ((h.classMap_const f).apply h (h.classMap_first.comp h h.classMap_second))).pair h h.classMap_second).membership h
      (h.classMap_const d)
  obtain ⟨e,typed,mem⟩ := decisions_set P X Z ca
  have iff (p x y : M) (mx : r x (h.first X)) : Decides (h:=h) e p x y ↔ Decides (h:=h) d p (h.value f x) y :=
    ⟨fun dec => ((mem p x y).1 dec).2.2,fun dec => (mem p x y).2 ⟨⟨(n.parts dec).1.1,mx⟩,(n.parts dec).2,dec⟩⟩
  refine ⟨e,⟨typed,?_,?_,?_,?_⟩,iff⟩
  · intro p mp q mq qp x y dec
    obtain ⟨⟨_,mx⟩,_,df⟩ := (mem p x y).1 dec
    exact (iff q x y mx).2 (n.mono p mp q mq qp _ y df)
  · intro p mp x mx
    obtain ⟨q,mq,qp,y,df⟩ := n.dense p mp _ (h.value_mem F.func mx)
    exact ⟨q,mq,qp,y,(iff q x y mx).2 df⟩
  · intro p x y z dy dz
    exact n.unique p _ y z ((mem p x y).1 dy).2.2 ((mem p x z).1 dz).2.2
  · intro p mp s ms t mt u fu dec
    have ft := sx.tuples s ms t mt
    apply n.preserve p mp s ms _ (F.preserve s ms t mt) u fu
    intro i mi
    rw [h.compose_value ft mi]
    exact (iff p _ _ (h.value_mem ft mi)).1 (dec i mi)

/-- If every endomorphism name agrees with the identity, a ground map admitting
a homomorphism name in the reverse direction is injective. -/
theorem injective_of_identity {P : ForcingOrder h} {X Y f d : M} (n : L.HomName P Y X d)
    (sx : L.Structure X) (F : L.Hom X Y f)
    (identity : ∀ e, L.HomName P X X e → ∀ p x y, Decides (h:=h) e p x y → y=x) :
    Injection h (h.first X) (h.first Y) f := by
  obtain ⟨e,m,atx⟩ := n.precompose sx F
  refine ⟨F.func,?_⟩
  intro x mx z mz eqn
  obtain ⟨p,mp⟩ := P.nonempty
  obtain ⟨q,_,_,y,dy⟩ := n.dense p mp _ (h.value_mem F.func mx)
  have dx := (atx q x y mx).2 dy
  have dz := (atx q z y mz).2 (eqn ▸ dy)
  exact (identity e m q x y dx).symm.trans (identity e m q z y dz)

end HomName

namespace GenericWVP
variable {H π : M → M}

/-- Generic WVP gives a decision different from the designated decreasing map. -/
theorem noncanonical (gw : GenericWVP N) (L : RelationalLanguage N) (cH : h.ClassMap H) (cπ : h.ClassMap π)
    (obj : ∀ i, OrdinalIn r i → L.Structure (H i))
    (hom : ∀ i j, OrdinalIn r j → (r i j ∨ i=j) → L.Hom (H j) (H i) (π (h.opair i j)))
    (diagonal : ∀ i, OrdinalIn r i → ∀ x, r x (h.first (H i)) → h.value (π (h.opair i i)) x=x)
    (noninj : ∀ i j, OrdinalIn r j → r i j → ¬Injection h (h.first (H j)) (h.first (H i)) (π (h.opair i j))) :
    ∃ i j, OrdinalIn r i ∧ OrdinalIn r j ∧ (r i j ∨ i=j) ∧ ∃ P : ForcingOrder h, ∃ d,
      L.HomName P (H j) (H i) d ∧ ∃ p x y, Decides (h:=h) d p x y ∧ y ≠ h.value (π (h.opair i j)) x := by
  classical
  by_contra none
  have agree {i j : M} (oi : OrdinalIn r i) (oj : OrdinalIn r j) (ij : r i j ∨ i=j)
      {P : ForcingOrder h} {d : M} (n : L.HomName P (H j) (H i) d) {p x y : M} (dec : Decides (h:=h) d p x y) :
      y=h.value (π (h.opair i j)) x := by
    by_contra bad
    exact none ⟨i,j,oi,oj,ij,P,d,n,p,x,y,dec,bad⟩
  let T : L.GenericReverseSystem := {
    obj := H
    arrow := π
    obj_class := cH
    arrow_class := cπ
    structureAt := obj
    hom := hom
    names i oi j oj P d n := by
      have ij : r i j ∨ i=j := by
        rcases h.ordinal_trichotomy oi oj with lt|eq|gt
        · exact Or.inl lt
        · exact Or.inr eq
        · exact (noninj _ _ oi gt (n.injective_of_identity (obj i oi) (hom _ _ oi (Or.inl gt)) (fun e m p x y dec =>
            (agree oi oi (Or.inr rfl) m dec).trans (diagonal i oi x (m.parts dec).1.2)))).elim
      exact ⟨ij,fun _ _ _ => agree oi oj ij n⟩ }
  exact (gw L).false T

private theorem stages_above {θ : M} (ot : OrdinalIn r θ) :
    ∃ t : M → M, h.ClassMap t ∧ (∀ i, OrdinalIn r i → OrdinalIn r (t i) ∧ r θ (t i)) ∧
      ∀ j, OrdinalIn r j → ∀ i, r i j → r (t i) (t j) := by
  let A (s : M) := h.unionPair (h.range s) (h.successor θ)
  have ca : h.ClassMap A := h.classMap_unionPair h.classMap_range (h.classMap_const _)
  obtain ⟨t,ct,rec⟩ := ModelOps.ordinal_recursion h (ca.comp h h.classMap_ordinalBound)
  have ord (i : M) (oi : OrdinalIn r i) : OrdinalIn r (t i) ∧ r θ (t i) := by
    obtain ⟨s,_,_,_,step⟩ := rec i oi
    exact ⟨step ▸ h.ordinalBound_ordinal (A s),step ▸ h.lt_ordinalBound ot (h.mem_unionPair.2 (Or.inr ((h.mem_successor _ _).2 (Or.inl rfl))))⟩
  refine ⟨t,ct,ord,?_⟩
  intro j oj i ij
  obtain ⟨s,_,fs,ev,step⟩ := rec j oj
  exact step ▸ h.lt_ordinalBound (ord i (Model.ordinal_mem oj ij)).1
    (h.mem_unionPair.2 (Or.inl (h.mem_range.2 ⟨i,ev i ij ▸ h.entry_value fs ij⟩)))

/-- The stages in the conclusion can both be taken above θ. -/
theorem noncanonical_above (gw : GenericWVP N) (L : RelationalLanguage N) {θ : M} (ot : OrdinalIn r θ)
    (cH : h.ClassMap H) (cπ : h.ClassMap π)
    (obj : ∀ i, OrdinalIn r i → r θ i → L.Structure (H i))
    (hom : ∀ i j, OrdinalIn r j → r θ i → (r i j ∨ i=j) → L.Hom (H j) (H i) (π (h.opair i j)))
    (diagonal : ∀ i, OrdinalIn r i → r θ i → ∀ x, r x (h.first (H i)) → h.value (π (h.opair i i)) x=x)
    (noninj : ∀ i j, OrdinalIn r j → r θ i → r i j →
      ¬Injection h (h.first (H j)) (h.first (H i)) (π (h.opair i j))) :
    ∃ i j, OrdinalIn r i ∧ OrdinalIn r j ∧ r θ i ∧ (r i j ∨ i=j) ∧ ∃ P : ForcingOrder h, ∃ d,
      L.HomName P (H j) (H i) d ∧ ∃ p x y, Decides (h:=h) d p x y ∧ y ≠ h.value (π (h.opair i j)) x := by
  obtain ⟨t,ct,ord,inc⟩ := stages_above (h:=h) ot
  let π' (p : M) := π (h.opair (t (h.first p)) (t (h.second p)))
  have cp : h.ClassMap π' := ((h.classMap_first.comp h ct).pair h (h.classMap_second.comp h ct)).comp h cπ
  have le {i j : M} (oj : OrdinalIn r j) (ij : r i j ∨ i=j) : r (t i) (t j) ∨ t i=t j :=
    ij.imp (inc j oj i) (congrArg t)
  obtain ⟨i,j,oi,oj,ij,P,d,n,p,x,y,dec,ne⟩ := gw.noncanonical L (ct.comp h cH) cp
    (fun i oi => obj _ (ord i oi).1 (ord i oi).2)
    (fun i j oj ij => by
      have oi := ij.elim (Model.ordinal_mem oj) (fun e => e ▸ oj)
      simpa only [π',h.first_pair,h.second_pair] using hom _ _ (ord j oj).1 (ord i oi).2 (le oj ij))
    (fun i oi x mx => by simpa only [π',h.first_pair,h.second_pair] using diagonal _ (ord i oi).1 (ord i oi).2 x mx)
    (fun i j oj ij => by
      simpa only [π',h.first_pair,h.second_pair] using
        noninj _ _ (ord j oj).1 (ord i (Model.ordinal_mem oj ij)).2 (inc j oj i ij))
  exact ⟨t i,t j,(ord i oi).1,(ord j oj).1,(ord i oi).2,le oj ij,P,d,n,p,x,y,dec,
    by simpa only [π',h.first_pair,h.second_pair] using ne⟩

end GenericWVP
end
end Cotorsion.GBC.RelationalLanguage
