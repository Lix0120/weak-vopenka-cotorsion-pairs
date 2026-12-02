import WvpCpc.GBC.CountableGeneric
import WvpCpc.GBC.HullColoring
import WvpCpc.GBC.HullSquareCC
import WvpCpc.GBC.PIDGenericTheorem
import WvpCpc.GBC.PIDHullCheck
import WvpCpc.GBC.PIDHullForcing

namespace Cotorsion.GBC
open Set Wilson Wilson.DirectedSet
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace ForcingOrder
variable (P : ForcingOrder h) (C : P.CheckNames)

/-- Forced PID gives a cofinal set with bounded colors in the ground model.
The ground model may have arbitrary external cardinality. -/
theorem bounded_of_forces_pid (N : NaturalNumbers h) {κ D p : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (dir : Directed (r:=r) D) (mp : r p P.carrier)
    (big : P.Forces uncountableFormula ![C.name κ,C.name N.set] p)
    (pid : P.Forces pidAllFormula ![C.name N.set] p) : BoundedSubadditive N D := by
  classical
  let A : Set M := {P.carrier,P.order,p,κ,N.set,D}
  let B : Set classes := {P.equalityClass,C.checkClass}
  obtain ⟨T,sa,sb,small,_,E,w⟩ := h.exists_countable_elementary A B (by simp [A]) (by simp [B])
  letI : Countable T.sets := small.to_subtype
  have pc : P.carrier ∈ T.sets := sa (by simp [A])
  have po : P.order ∈ T.sets := sa (by simp [A])
  have hn : N.set ∈ T.sets := sa (by simp [A])
  have eqs : P.equalityClass ∈ T.classes := sb (by simp [B])
  have cks : C.checkClass ∈ T.classes := sb (by simp [B])
  let Q := E.restrictOrder w P pc po
  let L := E.naturalNumbers w N hn
  let k : T.sets := ⟨κ,sa (by simp [A])⟩
  let S : T.sets := ⟨D,sa (by simp [A])⟩
  let q : T.sets := ⟨p,sa (by simp [A])⟩
  let K := E.restrictCheckNames w Q C cks rfl
  have mq : T.mem r q Q.carrier := mp
  have eqκ : (K.name k).1=C.name κ := E.restrictCheckNames_val w Q C cks rfl k
  have eqω : (K.name L.set).1=C.name N.set := E.restrictCheckNames_val w Q C cks rfl L.set
  have kn : Subtype.val ∘ ![K.name k,K.name L.set] = ![C.name κ,C.name N.set] := by
    funext i
    fin_cases i
    · exact eqκ
    · exact eqω
  have wn : Subtype.val ∘ ![K.name L.set] = ![C.name N.set] := by
    funext i
    fin_cases i
    exact eqω
  have fb := E.forces_iff w P Q rfl rfl eqs uncountableFormula ![K.name k,K.name L.set] q mq
  have fp := E.forces_iff w P Q rfl rfl eqs pidAllFormula ![K.name L.set] q mq
  rw [kn] at fb
  rw [wn] at fp
  obtain ⟨_,qg,g⟩ := Q.exists_generic_of_countable mq
  exact (E.boundedSubadditive w h N hn S).1
    (g.bounded_of_forces_pid K L ((E.ordinal k).2 ok) ((E.subset L.set k).2 inf)
      (E.squareCC w h P pc po k cc) ((E.upperBounds w h k S).2 upper)
      ((E.directedSet w h S).2 dir) qg (fb.2 big) (fp.2 pid))

end ForcingOrder

/-- Proposition B.1(ii), the P-ideal dichotomy case, in every material GBC model. -/
theorem proposition_B_1_ii_pid (N : NaturalNumbers h) {κ p : M} (P : ForcingOrder h)
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ) (mp : r p P.carrier)
    (big : P.Forces ForcingOrder.uncountableFormula ![P.checkNames.name κ,P.checkNames.name N.set] p)
    (pid : P.Forces ForcingOrder.pidAllFormula ![P.checkNames.name N.set] p) :
    BoundedGraph.ColoringHypothesis h N κ := by
  intro X _
  apply no_stronglyUnbounded_of_bounded N
  exact P.bounded_of_forces_pid P.checkNames N ok inf cc
    (fun _ s i => BoundedGraph.upper_subsetsLE N ok inf s i)
    (BoundedGraph.directed_subsetsLE N ok inf) mp big pid

end Cotorsion.GBC
