import WvpCpc.GBC.RelationalPresheaf

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section
open scoped Classical

/-- Restriction of the tagged presheaf element to the vertices in U. -/
def restrictElement (U z : M) := h.opair (h.first z) (h.restrict (h.second z) U)

theorem restrictElement_class {U z : M → M} (cU : h.ClassMap U) (cz : h.ClassMap z) :
    h.ClassMap (fun p => restrictElement (h:=h) (U p) (z p)) :=
  (cz.comp h h.classMap_first).pair h (h.classMap_restrict (cz.comp h h.classMap_second) cU)

/-- A presheaf thread over collapse conditions is the restriction of gαβ
at every condition. -/
theorem collapse_thread_eq {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {stage label : M → M} (cs : h.ClassMap stage) (cl : h.ClassMap label)
    (sub : ∀ p, r p (N.words (h.first (T.obj b))) → SubsetOf r (stage p) (h.first (T.obj b)))
    (mem : ∀ p, r p (N.words (h.first (T.obj b))) → r (label p) (T.presheaf a (L.induced (T.obj b) (stage p))))
    (cover : ∀ p, r p (N.words (h.first (T.obj b))) → SubsetOf r (h.range p) (stage p))
    (extend : ∀ p, r p (N.words (h.first (T.obj b))) → ∀ q, r q (N.words (h.first (T.obj b))) → SubsetOf r p q →
      SubsetOf r (stage p) (stage q) ∧ label p = restrictElement (h:=h) (stage p) (label q)) :
    ∀ p, r p (N.words (h.first (T.obj b))) → label p = restrictElement (h:=h) (stage p) (T.distinguished a b) := by
  let W := N.words (h.first (T.obj b))
  have parts {p : M} (mp : r p W) := T.presheaf_parts (mem p mp)
  have stageF {p : M} (mp : r p W) : IsFunction r (stage p) (h.first (T.obj (h.first (label p)))) (h.second (label p)) := by
    simpa only [L.induced_carrier] using (parts mp).2.1.func
  let F : T.CollapseFamily a b := {
    domain := stage
    tag := h.first ∘ label
    map := h.second ∘ label
    domain_class := cs
    tag_class := cl.comp h h.classMap_first
    map_class := cl.comp h h.classMap_second
    subset := sub
    covers := cover
    stage := fun _ m => (parts m).1
    hom := fun _ m => (parts m).2.1
    injective := fun _ m lt => by simpa only [L.induced_carrier] using (parts m).2.2 lt
    grow := fun p mp q mq pq => (extend p mp q mq pq).1
    sameTag := fun p mp q mq pq => by
      simpa only [Function.comp_apply,restrictElement,h.first_pair] using congrArg h.first (extend p mp q mq pq).2.symm
    agree := fun p mp q mq pq x mx => by
      simpa only [Function.comp_apply,restrictElement,h.second_pair,h.restrict_value _ mx] using
        congrArg (fun t => h.value (h.second t) x) (extend p mp q mq pq).2.symm }
  intro p mp
  let z := T.distinguished a b
  have gz := (T.presheaf_parts (T.distinguished_mem oa ob)).2.1
  have eqs : h.first (label p)=h.first z ∧
      ∀ x, r x (stage p) → h.value (h.second (label p)) x=h.value (h.second z) x := by
    rcases F.unique_thread oa ob inc with first | later
    · obtain ⟨ab,all⟩ := first
      have no : ¬r b a := fun ba => h.mem_irrefl b (((h.ordinal_subset oa ob).2 ab) _ ba)
      simpa only [z,distinguished,if_neg no,h.first_pair,h.second_pair,F,Function.comp_apply] using all p mp
    · obtain ⟨ba,all⟩ := later
      obtain ⟨tag,values⟩ := all p mp
      refine ⟨by simpa only [z,distinguished,if_pos ba,h.first_pair,F,Function.comp_apply] using tag,?_⟩
      intro x mx
      simpa only [z,distinguished,if_pos ba,h.second_pair,h.identity_value (sub p mp x mx),F,Function.comp_apply] using values x mx
  have eqn : h.second (label p) = h.restrict (h.second z) (stage p) := by
    apply h.function_ext (stageF mp) (h.restrict_function (fun x mx => eqs.1.symm ▸ h.value_mem gz.func (sub p mp x mx)))
    exact fun x mx => (eqs.2 x mx).trans (h.restrict_value _ mx).symm
  exact (T.presheaf_pair (mem p mp)).trans (congrArg₂ h.opair eqs.1 eqn)

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
