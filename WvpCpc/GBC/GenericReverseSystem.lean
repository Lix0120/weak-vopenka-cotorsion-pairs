import WvpCpc.GBC.CollapseHomName

namespace Cotorsion.GBC.RelationalLanguage
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} (L : RelationalLanguage N)
noncomputable section

/-- A witness to failure of generic weak Vopěnka, for one material relational language. -/
structure GenericReverseSystem where
  obj : M → M
  arrow : M → M
  obj_class : h.ClassMap obj
  arrow_class : h.ClassMap arrow
  structureAt : ∀ i, OrdinalIn r i → L.Structure (obj i)
  hom : ∀ i j, OrdinalIn r j → (r i j ∨ i=j) → L.Hom (obj j) (obj i) (arrow (h.opair i j))
  names : ∀ i, OrdinalIn r i → ∀ j, OrdinalIn r j → ∀ (P : ForcingOrder h) d, L.HomName P (obj j) (obj i) d →
    (r i j ∨ i=j) ∧ ∀ p x y, Decides (h := h) d p x y → y = h.value (arrow (h.opair i j)) x

/-- Generic weak Vopěnka for all set-sized finitary relational languages of the model. -/
def GenericWVP (N : NaturalNumbers h) := ∀ L : RelationalLanguage N, IsEmpty L.GenericReverseSystem

namespace GenericReverseSystem
variable {L} (T : L.GenericReverseSystem)

abbrev map (i j : M) := T.arrow (h.opair i j)

theorem unique {i j f : M} (oi : OrdinalIn r i) (oj : OrdinalIn r j) (fhom : L.Hom (T.obj j) (T.obj i) f) :
    (r i j ∨ i=j) ∧ f=T.map i j := by
  let P := N.collapse h.emptySet
  obtain ⟨p,mp⟩ := P.nonempty
  obtain ⟨d,nd,ev⟩ := HomName.check P (T.structureAt _ oj) fhom
  obtain ⟨ij,agree⟩ := T.names i oi j oj P d nd
  exact ⟨ij,h.function_ext fhom.func (T.hom i j oj ij).func (fun x mx => agree p x _ ((ev p mp x mx _).2 rfl))⟩

theorem map_id {i : M} (oi : OrdinalIn r i) : T.map i i = h.identity (h.first (T.obj i)) :=
  (T.unique oi oi (Hom.id (T.structureAt i oi))).2.symm

theorem map_comp {i j l : M} (ol : OrdinalIn r l) (jl : r j l ∨ j=l) (ij : r i j ∨ i=j) :
    h.compose (T.map j l) (T.map i j) = T.map i l := by
  have oj : OrdinalIn r j := jl.elim (Model.ordinal_mem ol) (fun e => e ▸ ol)
  have oi : OrdinalIn r i := ij.elim (Model.ordinal_mem oj) (fun e => e ▸ oj)
  exact (T.unique oi ol ((T.hom j l ol jl).comp (T.structureAt l ol) (T.hom i j oj ij))).2

theorem no_up {i j f : M} (oj : OrdinalIn r j) (ij : r i j) : ¬ L.Hom (T.obj i) (T.obj j) f := by
  intro hom
  rcases (T.unique oj (Model.ordinal_mem oj ij) hom).1 with ji | eq
  · exact h.mem_irrefl j (oj.1 _ ij _ ji)
  · exact h.mem_irrefl i (eq ▸ ij)

/-- The partial homomorphisms at all collapse conditions agree with the one ground arrow. -/
theorem collapse_agree {i j : M} (oi : OrdinalIn r i) (oj : OrdinalIn r j)
    (F : L.PartialMaps (T.obj j) (T.obj i)) : (r i j ∨ i=j) ∧
    ∀ p, r p (N.words (h.first (T.obj j))) → ∀ x, r x (F.domain p) → h.value (F.map p) x = h.value (T.map i j) x := by
  obtain ⟨d,nd,atp⟩ := F.name (T.structureAt j oj)
  obtain ⟨ij,eq⟩ := T.names i oi j oj _ d nd
  exact ⟨ij,fun p mp x mx => eq p x _ ((atp _ mp _ _).2 ⟨mx,rfl⟩)⟩

theorem no_injective_collapse {i j : M} (oi : OrdinalIn r i) (oj : OrdinalIn r j)
    (large : ∀ f, ¬ Injection h (h.first (T.obj j)) (h.first (T.obj i)) f) (F : L.PartialMaps (T.obj j) (T.obj i))
    (injective : ∀ p, r p (N.words (h.first (T.obj j))) → Injection h (F.domain p) (h.first (T.obj i)) (F.map p)) : False := by
  obtain ⟨ij,eq⟩ := T.collapse_agree oi oj F
  exact large _ (F.injective_ground (T.hom i j oj ij) eq injective)

end GenericReverseSystem
end
end Cotorsion.GBC.RelationalLanguage
