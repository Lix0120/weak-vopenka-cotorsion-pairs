import WvpCpc.GBC.ISPStationary
import WvpCpc.GBC.HullOperations

namespace Cotorsion.GBC.Wilson.DirectedSet
open InverseSystem.Material InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

structure ColoringWitnesses (h : Model r classes) (D c : M) where
  bound : M → M
  missing : M → M
  bad : M → M
  bound_class : h.ClassMap bound
  missing_class : h.ClassMap missing
  bad_class : h.ClassMap bad
  bound_spec : ∀ b, (∃ z, r z D ∧ ∀ x, r x b → SubsetOf r x z) →
    r (bound b) D ∧ ∀ x, r x b → SubsetOf r x (bound b)
  missing_spec : ∀ H, (∃ z, r z D ∧ ∀ y, r y H → ¬SubsetOf r z y) →
    r (missing H) D ∧ ∀ y, r y H → ¬SubsetOf r (missing H) y
  bad_spec : ∀ H n, (∃ x, r x H ∧ ∃ y, r y H ∧ SubsetOf r x y ∧ ¬SubsetOf r (color (h:=h) c x y) n) →
    let z := bad (h.opair H n)
    r (h.first z) H ∧ r (h.second z) H ∧ SubsetOf r (h.first z) (h.second z) ∧
      ¬SubsetOf r (color (h:=h) c (h.first z) (h.second z)) n

theorem coloringWitnesses_exists (D c : M) : Nonempty (ColoringWitnesses h D c) := by
  let B := {p | r (h.second p) D ∧ ∀ x, r x (h.first p) → SubsetOf r x (h.second p)}
  have cb : B ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    (h.all_mem_class h.classMap_first (h.subset_class h.classMap_second (h.classMap_first.comp h h.classMap_second)))
  let C := {p | r (h.second p) D ∧ ∀ y, r y (h.first p) → ¬SubsetOf r (h.second p) y}
  have cc : C ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const D))
    (h.all_mem_class h.classMap_first (h.class_neg (h.subset_class (h.classMap_first.comp h h.classMap_second) h.classMap_second)))
  let R := {p | let v := h.second p; let H := h.first (h.first p); let n := h.second (h.first p)
    r (h.first v) H ∧ r (h.second v) H ∧ SubsetOf r (h.first v) (h.second v) ∧
      ¬SubsetOf r (color (h:=h) c (h.first v) (h.second v)) n}
  let x := h.classMap_second.comp h h.classMap_first
  let y := h.classMap_second.comp h h.classMap_second
  let H := h.classMap_first.comp h h.classMap_first
  have cr : R ∈ classes := h.class_conj (x.membership h H) (h.class_conj (y.membership h H) (h.class_conj (h.subset_class x y)
    (h.class_neg (h.subset_class ((h.classMap_const c).apply h (x.pair h y)) (h.classMap_first.comp h h.classMap_second)))))
  obtain ⟨b,cB,sB⟩ := h.choiceMap cb
  obtain ⟨v,cC,sC⟩ := h.choiceMap cc
  obtain ⟨f,cR,sR⟩ := h.choiceMap cr
  have br (a z : M) : Rel r B a z ↔ r z D ∧ ∀ x, r x a → SubsetOf r x z := by simp [B,h.rel_iff]
  have vr (a z : M) : Rel r C a z ↔ r z D ∧ ∀ y, r y a → ¬SubsetOf r z y := by simp [C,h.rel_iff]
  refine ⟨⟨b,v,f,cB,cC,cR,fun a ⟨z,mz⟩ => (br _ _).1 (sB _ ⟨_,(br _ _).2 mz⟩),
    fun a ⟨z,mz⟩ => (vr _ _).1 (sC _ ⟨_,(vr _ _).2 mz⟩),?_⟩⟩
  rintro a n ⟨i,mi,j,mj,ij,no⟩
  have m := sR (h.opair a n) ⟨h.opair i j,(h.rel_iff _).2 (by simpa [R] using And.intro mi (And.intro mj (And.intro ij no)))⟩
  simpa only [h.rel_iff,R,Set.mem_setOf_eq,h.first_pair,h.second_pair] using m

private def rowTrace (D c p : M) := h.interSet (colorRow h D c (h.second p) (h.second (h.first p))) (h.first (h.first p))

private theorem rowTrace_class (D c : M) : h.ClassMap (rowTrace (h:=h) D c) :=
  h.classMap_interSet (colorRow_class h.classMap_second (h.classMap_first.comp h h.classMap_second)) (h.classMap_first.comp h h.classMap_first)

def rowTraces (N : NaturalNumbers h) (D c p : M) := h.range (h.table _ (rowTrace_class (h:=h) D c) p N.set)

theorem rowTraces_class (N : NaturalNumbers h) (D c : M) : h.ClassMap (rowTraces N D c) :=
  ((rowTrace_class (h:=h) D c).table h (h.classMap_const N.set)).comp h h.classMap_range

theorem rowTraces_countable (N : NaturalNumbers h) (D c p : M) : CardLE h (rowTraces N D c p) N.set := by
  let cf := (h.classMap_const p).pair h h.classMap_id |>.comp h (rowTrace_class (h:=h) D c)
  have eq : rowTraces N D c p = h.classImage cf N.set := by
    apply h.extensional
    intro z
    obtain ⟨_,ft,ev⟩ := h.table_function (rowTrace_class (h:=h) D c) p N.set
    rw [rowTraces,word_range ft,h.mem_classImage]
    exact exists_congr fun i => and_congr_right fun mi => by rw [ev i mi]; rfl
  exact eq ▸ CardLE.image_le cf

theorem rowTrace_mem (N : NaturalNumbers h) (D c b e : M) {n : M} (mn : r n N.set) :
    r (h.interSet (colorRow h D c n e) b) (rowTraces N D c (h.opair b e)) := by
  obtain ⟨_,ft,ev⟩ := h.table_function (rowTrace_class (h:=h) D c) (h.opair b e) N.set
  apply (word_range ft).2 ⟨n,mn,?_⟩
  simp [ev n mn,rowTrace]

end
end Cotorsion.GBC.Wilson.DirectedSet
