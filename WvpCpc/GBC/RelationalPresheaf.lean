import WvpCpc.GBC.RelationalThinning
import WvpCpc.GBC.CardinalBounds
import WvpCpc.GBC.CollapsePresheaf

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {L : RelationalLanguage N} (T : L.GenericReverseSystem)
noncomputable section
open scoped Classical

private theorem member_class {a C t : M → M} (ca : h.ClassMap a) (cC : h.ClassMap C) (ct : h.ClassMap t) :
    {p | L.Hom (C p) (T.obj (h.first (t p))) (h.second (t p)) ∧
      (r (h.first (t p)) (a p) → Injection h (h.first (C p)) (h.first (T.obj (h.first (t p)))) (h.second (t p)))} ∈ classes := by
  let index := ct.comp h h.classMap_first
  let target := index.comp h T.obj_class
  let f := ct.comp h h.classMap_second
  exact h.class_conj (L.hom_class cC target f) (h.implication_class (index.membership h ca)
    (ModelOps.injection_class h (cC.comp h h.classMap_first) (target.comp h h.classMap_first) f))

private def targets (a : M) := h.unionSet (h.classImage (T.obj_class.comp h h.classMap_first) (h.successor a))
private theorem targets_class : h.ClassMap T.targets :=
  (h.classMap_classImage (T.obj_class.comp h h.classMap_first) h.classMap_successor).comp h h.classMap_unionSet

/-- Fα(C) = Hom(C,Hα) ⊔ ∐γ<α Inj(C,Hγ), with γ as the summand index. -/
def presheaf (a C : M) := h.classSection (T.member_class (h.classMap_first.comp h h.classMap_first)
  (h.classMap_first.comp h h.classMap_second) h.classMap_second)
  (h.opair a C) (h.product (h.successor a) (h.functions (h.first C) (T.targets a)))

theorem presheaf_class {a C : M → M} (ca : h.ClassMap a) (cC : h.ClassMap C) : h.ClassMap (fun p => T.presheaf (a p) (C p)) :=
  h.classMap_classSection _ (ca.pair h cC) (h.classMap_product (ca.comp h h.classMap_successor)
    (ModelOps.classMap_functions h (cC.comp h h.classMap_first) (ca.comp h T.targets_class)))

theorem mem_presheaf_pair {a C γ f : M} : r (h.opair γ f) (T.presheaf a C) ↔
    (r γ a ∨ γ=a) ∧ L.Hom C (T.obj γ) f ∧ (r γ a → Injection h (h.first C) (h.first (T.obj γ)) f) := by
  simp only [presheaf,h.mem_classSection,h.pair_mem_product,h.mem_functions,h.first_pair,h.second_pair,Set.mem_setOf_eq,h.mem_successor,Function.comp_apply]
  constructor
  · exact fun m => ⟨m.1.1.symm,m.2⟩
  · rintro ⟨ga,mf,inj⟩
    refine ⟨⟨ga.symm,Model.IsFunction_mono mf.func (fun x mx => ?_)⟩,mf,inj⟩
    exact (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage _ _ _).2 ⟨γ,(h.mem_successor _ _).2 ga.symm,rfl⟩,mx⟩

theorem presheaf_pair {a C z : M} (mz : r z (T.presheaf a C)) : z=h.opair (h.first z) (h.second z) := by
  obtain ⟨γ,_,f,_,rfl⟩ := h.mem_product.1 ((h.mem_classSection _).1 mz).1
  simp

theorem presheaf_parts {a C z : M} (mz : r z (T.presheaf a C)) :
    (r (h.first z) a ∨ h.first z=a) ∧ L.Hom C (T.obj (h.first z)) (h.second z) ∧
      (r (h.first z) a → Injection h (h.first C) (h.first (T.obj (h.first z))) (h.second z)) :=
  T.mem_presheaf_pair.1 (T.presheaf_pair mz ▸ mz)

def pull (f z : M) := h.opair (h.first z) (h.compose f (h.second z))

theorem pull_mem {a C C' f z : M} (sC : L.Structure C) (hf : L.Hom C C' f)
    (inj : Injection h (h.first C) (h.first C') f) (mz : r z (T.presheaf a C')) :
    r (pull (h:=h) f z) (T.presheaf a C) := by
  obtain ⟨m,hom,inject⟩ := T.presheaf_parts mz
  exact T.mem_presheaf_pair.2 ⟨m,hf.comp sC hom,fun lt => inj.then_inj (inject lt)⟩

/-- The distinguished element of Fα(Hβ) in the proof of Theorem 3.1. -/
def distinguished (a b : M) :=
  if r b a then h.opair b (h.identity (h.first (T.obj b))) else h.opair a (T.map a b)

theorem distinguished_mem {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b) :
    r (T.distinguished a b) (T.presheaf a (T.obj b)) := by
  by_cases ba : r b a
  · rw [distinguished,if_pos ba]
    exact T.mem_presheaf_pair.2 ⟨Or.inl ba,Hom.id (T.structureAt b ob),fun _ => ModelOps.inclusion_injection h (fun _ m => m)⟩
  · rw [distinguished,if_neg ba]
    have ab := (h.ordinal_trichotomy oa ob).elim Or.inl (fun d => Or.inr (d.resolve_right ba))
    exact T.mem_presheaf_pair.2 ⟨Or.inr rfl,T.hom a b ob ab,fun e => (h.mem_irrefl a e).elim⟩

theorem unique_presheaf {a b : M} (oa : OrdinalIn r a) (ob : OrdinalIn r b)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {z : M} (mz : r z (T.presheaf a (T.obj b))) : z=T.distinguished a b := by
  obtain ⟨ga,hom,inj⟩ := T.presheaf_parts mz
  let g := h.first z
  have og := ga.elim (Model.ordinal_mem oa) (fun e => e ▸ oa)
  obtain ⟨gb,f⟩ := T.unique og ob hom
  rw [T.presheaf_pair mz]
  rcases ga with lt | eq
  · have same := gb.resolve_left (fun q => inc b ob g q _ (inj lt))
    simp only [distinguished,if_pos (same ▸ lt : r b a),same,f,T.map_id ob]
  · have no : ¬r b a := fun ba => h.mem_irrefl b (((h.ordinal_subset oa ob).2 (eq ▸ gb)) _ ba)
    simp only [distinguished,if_neg no,eq,f]

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem
