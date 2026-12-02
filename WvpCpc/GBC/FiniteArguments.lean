import WvpCpc.GBC.GameHull
import WvpCpc.GBC.RelationalHomName

namespace Cotorsion.GBC.Model
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

theorem mem_natOrdinal_iff {n : ℕ} {x : M} : r x (h.natOrdinal n) ↔ ∃ i : Fin n, x=h.natOrdinal i.val := by
  constructor
  · induction n with
    | zero => exact fun mx => (h.not_mem_empty _ mx).elim
    | succ n ih =>
      intro mx
      rcases (h.mem_successor _ _).1 mx with eq | mx
      · exact ⟨Fin.last n,eq⟩
      · obtain ⟨i,eq⟩ := ih mx
        exact ⟨i.castSucc,eq⟩
  · rintro ⟨i,rfl⟩
    exact h.natOrdinal_mem i.isLt

def finFunction {n : ℕ} (x : Fin n → M) :=
  h.finiteUnion (fun i => let v := h.opair (h.natOrdinal i.val) (x i); h.upair v v)

theorem mem_finFunction {n : ℕ} {x : Fin n → M} {p : M} :
    r p (h.finFunction x) ↔ ∃ i, p=h.opair (h.natOrdinal i.val) (x i) := by
  simp only [finFunction,h.mem_finiteUnion,h.mem_upair,or_self]

theorem finFunction_class {n : ℕ} {x : Fin n → M → M} (cx : ∀ i, h.ClassMap (x i)) :
    h.ClassMap (fun p => h.finFunction (fun i => x i p)) :=
  h.classMap_finiteUnion (fun i => NaturalNumbers.singleton_class ((h.classMap_const _).pair h (cx i)))

theorem finFunction_entry {n : ℕ} (x : Fin n → M) (i : Fin n) : GraphEntry r (h.finFunction x) (h.natOrdinal i.val) (x i) :=
  h.graphEntry_iff.2 (h.mem_finFunction.2 ⟨i,rfl⟩)

theorem finFunction_function {n : ℕ} {x : Fin n → M} {X : M} (mx : ∀ i, r (x i) X) : IsFunction r (h.natOrdinal n) X (h.finFunction x) := by
  constructor
  · intro p mp
    obtain ⟨i,rfl⟩ := h.mem_finFunction.1 mp
    exact ⟨_,_,h.natOrdinal_mem i.isLt,mx i,h.ordered_iff.2 rfl⟩
  · intro a ma
    obtain ⟨i,rfl⟩ := h.mem_natOrdinal_iff.1 ma
    refine ⟨x i,h.finFunction_entry x i,fun y ey => ?_⟩
    obtain ⟨j,eq⟩ := h.mem_finFunction.1 (h.graphEntry_iff.1 ey)
    exact (h.opair_inj eq).2.trans (congrArg x (Fin.ext (h.natOrdinal_injective (h.opair_inj eq).1).symm))

theorem finFunction_value {n : ℕ} {x : Fin n → M} {X : M} (mx : ∀ i, r (x i) X) (i : Fin n) :
    h.value (h.finFunction x) (h.natOrdinal i.val)=x i :=
  h.value_eq_of_entry (h.finFunction_function mx) (h.natOrdinal_mem i.isLt) (h.finFunction_entry x i)

end
end Cotorsion.GBC.Model

namespace Cotorsion.GBC.RelationalLanguage.HomName
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} {P : ForcingOrder h} {X Y d : M}
variable (name : L.HomName P X Y d)
include name

theorem preserve_finite {n : ℕ} {p s : M} {x y : Fin n → M} (mp : r p P.carrier) (ms : r s L.symbols)
    (arity : h.value L.arity s=h.natOrdinal n) (rel : r (h.finFunction x) (relation (h:=h) X s))
    (dec : ∀ i, Decides (h:=h) d p (x i) (y i)) : r (h.finFunction y) (relation (h:=h) Y s) := by
  have mx := fun i => (name.parts (dec i)).1.2
  have my := fun i => (name.parts (dec i)).2
  apply name.preserve _ mp _ ms _ rel _ (arity.symm ▸ h.finFunction_function my)
  intro j mj
  obtain ⟨i,rfl⟩ := h.mem_natOrdinal_iff.1 (arity ▸ mj)
  simpa only [h.finFunction_value mx,h.finFunction_value my] using dec i

end Cotorsion.GBC.RelationalLanguage.HomName
