import WvpCpc.GBC.WilsonProjectionLaws
import WvpCpc.GBC.WilsonTowerCritical

namespace Cotorsion.GBC.Wilson
open InternalModule InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem stage_parts {D H i s T : M} {X : Fields M} (tr : TransitiveSet r D) (hH : r H D)
    (tag : r (h.opair i (h.opair s (node h X T))) H) : r i D ∧ r s D ∧ (∀ k, r (X k) D) ∧ r T D := by
  have p := pair_parts_mem tr (tr _ hH _ tag)
  have q := pair_parts_mem tr p.2
  have n := pair_parts_mem tr q.2
  have v := pair_parts_mem tr n.1
  have a := pair_parts_mem tr v.1
  have b := pair_parts_mem tr v.2
  exact ⟨p.1,q.1,fun k => by fin_cases k; exacts [a.1,a.2,b.1,b.2],n.2⟩


namespace TowerHistory

/-- The projection at κ+1 in the image history, with the linearity and compatibility equations. -/
theorem projection_at_successor (X : M → Fields M) (F g : M → M) (hg : h.ClassMap g) (s : M)
    (node_eq : ∀ i,OrdinalIn r i → g i = node h (X i) (F i))
    {V W j κ D : M} (J : LocalEmbedding h V W j) (ok : OrdinalIn r κ) (ne : κ ≠ h.emptySet)
    (lim : h.successor (h.unionSet κ) ≠ κ) (jump : r κ (h.value j κ)) (fi : ∀ i,r i κ → h.value j i = i)
    (L : ClosedDomain h D) (dV : r D V) (histD : r (history h s hg κ) D)
    (sub : SubsetOf r (history h s hg (h.successor κ)) (h.value j (history h s hg κ)))
    (fs : ∀ a,r a s → h.value j a = a) (fixed : ∀ i,r i κ → ∀ x,r x (X i 0) → h.value j x = x)
    (law : ProjectionLaw h D (history h s hg κ) κ s (X κ) (F κ))
    (leg : ∀ i,r i κ → IsFunction r (X κ 0) (X i 0) (h.value (F κ) i)) :
    let k := h.successor κ
    let Y := h.value j ∘ X κ
    let q := h.value (h.value j (F κ)) k
    Linear h s Y (X k) q ∧ (∀ x,r x (X κ 0) → r (h.value j x) (Y 0)) ∧
    (∀ x,r x (X κ 0) → ∀ y,r y (X κ 0) → h.value j (h.bin (X κ 2) x y) = h.bin (Y 2) (h.value j x) (h.value j y)) ∧
    (∀ a,r a s → ∀ x,r x (X κ 0) → h.value j (h.bin (X κ 3) a x) = h.bin (Y 3) a (h.value j x)) ∧
    ∀ i,r i κ → ∀ x,r x (X κ 0) → h.value (h.value (F k) i) (h.value q (h.value j x)) = h.value (h.value (F κ) i) x := by
  intro k Y q
  have last (i) (oi : OrdinalIn r i) : r (h.opair i (h.opair s (node h (X i) (F i)))) (history h s hg i) :=
    (mem_history h s hg).2 ⟨i,(h.mem_successor _ _).2 (Or.inl rfl),by rw [node_eq i oi]⟩
  obtain ⟨kD,sD,XD,FD⟩ := stage_parts L.trans histD (last κ ok)
  have mem {x y : M} (xd : r x D) (yd : r y D) := (J.mem (J.source _ dV _ xd) (J.source _ dV _ yd)).1
  have f0 := h.empty_mem_ordinal ok ne
  have ring := (fixed_stage h s hg J f0 (J.source _ dV _ histD) (fi _ f0) sub).1
  have bk := J.successor_mem_of_limit (J.source _ dV _ kD) ok lim jump
  have tag := sub _ (last k (h.successor_ordinal ok))
  have hD := J.closedDomain dV L
  obtain ⟨_,_,YD,SD⟩ := stage_parts hD.trans ((J.mem (J.source _ dV _ histD) dV).1 histD) tag
  have transferred := J.transfer_projection L dV histD kD sD XD FD law
  rw [ring] at transferred
  obtain ⟨lin,coh⟩ := transferred k bk (X k) YD (F k) SD tag
  have app {f x} (hf : r f D) (hx : r x D) := J.value_in_domain dV L hf hx
  have bin {o a b} (ho : r o D) (ha : r a D) (hb : r b D) :
      h.value j (h.bin o a b) = h.bin (h.value j o) (h.value j a) (h.value j b) := by
    unfold Model.bin
    rw [app (L.value _ ho _ ha) hb,app ho ha]
  refine ⟨lin,fun x hx => mem (L.trans _ (XD 0) _ hx) (XD 0) hx,fun x hx y hy => bin (XD 2) (L.trans _ (XD 0) _ hx) (L.trans _ (XD 0) _ hy),?_,?_⟩
  · intro a ha x hx
    have eq := bin (XD 3) (L.trans _ sD _ ha) (L.trans _ (XD 0) _ hx)
    rwa [fs a ha] at eq
  · intro i hi x hx
    have iD := L.trans _ kD _ hi
    have xD := L.trans _ (XD 0) _ hx
    have val := app (L.value _ FD _ iD) xD
    rw [app FD iD,fi _ hi] at val
    exact (coh i ((h.mem_successor _ _).2 (Or.inr hi)) _ (mem xD (XD 0) hx)).trans
      (val.symm.trans (fixed i hi _ (h.value_mem (leg i hi) hx)))

end TowerHistory

end
end Cotorsion.GBC.Wilson

namespace Cotorsion.GBC.InternalModule.Diagram.IsRecursion
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {C : Fin 2 → Set M} {R : RingFields M} {G : Set M} {c : Choices h C R} {hc : C 0 ∈ classes} {X₀ : Fields M}
variable (T : IsRecursion c hc X₀ G)
noncomputable section

private abbrev hist (a : M) := TowerHistory.history h (R 0) T.nodeMap_class a

include T in
private theorem record (hX : RightModule h R X₀) {i : M} (oi : OrdinalIn r i) :
    h.classValue G i = node h (towerObject h G i) (towerRow h G i) :=
  (T.stages i oi).1.unique (h.classValue_rel (T.stages i oi).1.exists) (T.node_rel hX oi)

private theorem projection_law (hX : RightModule h R X₀) {κ : M} (ok : OrdinalIn r κ) (D : M) :
    ProjectionLaw h D (T.hist κ) κ (R 0) (towerObject h G κ) (towerRow h G κ) := by
  intro b hb Y _ F _ tag
  obtain ⟨i,_,eq⟩ := (TowerHistory.mem_history h (R 0) T.nodeMap_class).1 tag
  obtain ⟨rfl,e⟩ := h.opair_inj eq
  have m := (h.opair_inj e).2
  rw [T.record hX (Model.ordinal_mem ok hb)] at m
  obtain ⟨rfl,rfl⟩ := node_injective m
  exact ⟨T.linear hX ok hb,fun _ hi _ hx => T.commutes hX ok hb hi hx⟩

/-- Projection at κ+1 in the image tower gives a section of the bonding map to κ. -/
theorem section_of_local_embedding (hX : RightModule h R X₀) {V W j κ D : M} (J : LocalEmbedding h V W j)
    (ok : OrdinalIn r κ) (ne : κ ≠ h.emptySet) (lim : h.successor (h.unionSet κ) ≠ κ)
    (jump : r κ (h.value j κ)) (fi : ∀ i,r i κ → h.value j i = i)
    (L : ClosedDomain h D) (dV : r D V) (histD : r (TowerHistory.history h (R 0) T.nodeMap_class κ) D)
    (sub : SubsetOf r (TowerHistory.history h (R 0) T.nodeMap_class (h.successor κ)) (h.value j (TowerHistory.history h (R 0) T.nodeMap_class κ)))
    (fs : ∀ a,r a (R 0) → h.value j a = a) (fixed : ∀ i,r i κ → ∀ x,r x (towerObject h G i 0) → h.value j x = x) :
    HasSection h C R (towerObject h G (h.successor κ)) (towerObject h G κ) (towerMap h G κ (h.successor κ)) := by
  obtain ⟨lin,mem,add,smul,lower⟩ := TowerHistory.projection_at_successor (towerObject h G) (towerRow h G) (h.classValue G)
    T.nodeMap_class (R 0) (fun _ => T.record hX) J ok ne lim jump fi L dV histD sub fs fixed (T.projection_law hX ok D)
    (fun _ hi => (T.linear hX ok hi).func)
  exact T.section_of_projection hX ok ne lim _ (h.value j) ((h.classMap_const j).apply h h.classMap_id) _ lin mem add smul lower

include T in
/-- Under WVP, a successor bonding map of the inverse system has a section. -/
theorem exists_section_of_modelWVP (hw : ModelWVP r classes) (hX : RightModule h R X₀) :
    ∃ κ, OrdinalIn r κ ∧ HasSection h C R (towerObject h G (h.successor κ)) (towerObject h G κ) (towerMap h G κ (h.successor κ)) := by
  obtain ⟨K,V,W,j,κ,δ,J,ok,ne,lim,jump,fi,od,_,closed,dV,histD,sub,fs,fixed⟩ := T.embedding_at_critical_point hw hX
  exact ⟨κ,ok,T.section_of_local_embedding hX J ok ne lim jump fi (K.closedDomain od closed) dV histD sub fs fixed⟩

end
end Cotorsion.GBC.InternalModule.Diagram.IsRecursion
