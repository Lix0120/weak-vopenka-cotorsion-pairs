import WvpCpc.Forcing.DenseSite
import Mathlib.Order.Zorn
import Mathlib.Order.Antichain

namespace Cotorsion.Forcing.DenseSite
open CategoryTheory Opposite Set
universe u v
noncomputable section
variable {P : Type u} [Preorder P]

/-- An antichain in a covering sieve generates a covering sieve. -/
theorem antichain_refinement {p : P} (S : Sieve p) (hs : S ∈ GrothendieckTopology.dense p) :
    ∃ A : Set P, (∀ a ∈ A, ∃ h : a ≤ p, S (homOfLE h)) ∧
      A.Pairwise (fun a b => ¬ ∃ r, r ≤ a ∧ r ≤ b) ∧
      ∀ q ≤ p, ∃ a ∈ A, ∃ r, r ≤ q ∧ r ≤ a := by
  let R (a b : P) := ¬ ∃ r, r ≤ a ∧ r ≤ b
  let D : Set P := {q | ∃ h : q ≤ p, S (homOfLE h)}
  let T : Set (Set P) := {A | A ⊆ D ∧ A.Pairwise R}
  obtain ⟨A,hA⟩ := zorn_subset T (by
    intro c hc hchain
    refine ⟨⋃₀ c,⟨sUnion_subset (fun t ht => (hc ht).1),?_⟩,fun t ht => subset_sUnion_of_mem ht⟩
    exact (pairwise_sUnion hchain.directedOn).2 (fun t ht => (hc ht).2))
  refine ⟨A,fun _ ha => hA.1.1 ha,hA.1.2,?_⟩
  intro q hq
  obtain ⟨t,g,ht⟩ := hs (homOfLE hq)
  by_contra! hn
  have hin (a) (ha : a ∈ A) : R t a := fun ⟨r,hr,hra⟩ => hn a ha r (hr.trans (leOfHom g)) hra
  have hsym : Symmetric R := fun _ _ h ⟨r,h₁,h₂⟩ => h ⟨r,h₂,h₁⟩
  have hT : insert t A ∈ T := ⟨insert_subset ⟨(leOfHom g).trans hq,ht⟩ hA.1.1,
    (pairwise_insert_of_symmetric hsym).2 ⟨hA.1.2,fun a ha _ => hin a ha⟩⟩
  have htA : t ∈ A := hA.2 hT (subset_insert _ _) (mem_insert _ _)
  exact hin t htA ⟨t,le_rfl,le_rfl⟩

attribute [local instance] Types.instFunLike Types.instConcreteCategory
variable {F G : Sheaf (GrothendieckTopology.dense (C := P)) (Type v)}

theorem surjective_of_locally_surjective (f : F ⟶ G) [Sheaf.IsLocallySurjective f] (p : P) :
    Function.Surjective (f.val.app (op p)) := by
  classical
  intro y
  let S := Presheaf.imageSieve f.val y
  have hs : S ∈ GrothendieckTopology.dense p := by
    exact Presheaf.imageSieve_mem (GrothendieckTopology.dense (C := P)) f.val (U := op p) y
  obtain ⟨A,hin,ant,pred⟩ := antichain_refinement S hs
  let hp (a : A) := (hin a a.2).choose
  let x (a : A) : F.val.obj (op a.val) := (hin a a.2).choose_spec.choose
  let U : Sieve p := {
    arrows := fun {q} _ => ∃ a : A, q ≤ a.val
    downward_closed := fun ⟨a,ha⟩ g => ⟨a,(leOfHom g).trans ha⟩ }
  have cover : U ∈ GrothendieckTopology.dense p := by
    intro q g
    obtain ⟨a,ha,r,hq,hr⟩ := pred q (leOfHom g)
    exact ⟨r,homOfLE hq,⟨⟨a,ha⟩,hr⟩⟩
  let family : Presieve.FamilyOfElements F.val U.arrows :=
    fun _ _ h => restrict F h.choose_spec (x h.choose)
  have compat : family.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible family).2
    intro q r g k h
    let h' := U.downward_closed h k
    have eq : h'.choose = h.choose := Subtype.ext (by
      by_contra ne
      exact ant h'.choose.2 h.choose.2 ne ⟨r,h'.choose_spec,(leOfHom k).trans h.choose_spec⟩)
    change restrict F h'.choose_spec (x h'.choose) = restrict F (leOfHom k) (restrict F h.choose_spec (x h.choose))
    rw [restrict_restrict]
    have agree {a b : A} (hr : r ≤ a.val) (hr' : r ≤ b.val) (e : a = b) :
        restrict F hr (x a) = restrict F hr' (x b) := by cases e; rfl
    exact agree _ _ eq
  let hF := (isSheaf_iff_isSheaf_of_type _ _).1 F.cond _ cover
  let z := hF.amalgamate family compat
  refine ⟨z,((isSheaf_iff_isSheaf_of_type _ _).1 G.cond _ cover).isSeparatedFor.ext ?_⟩
  intro q g h
  rw [← FunctorToTypes.naturality]
  rw [show F.val.map g.op z = family g h from hF.valid_glue compat g h]
  change f.val.app _ (F.val.map (homOfLE h.choose_spec).op (x h.choose)) = _
  rw [FunctorToTypes.naturality]
  have hf (a : A) : f.val.app (op a.val) (x a) = G.val.map (homOfLE (hp a)).op y :=
    (hin a a.2).choose_spec.choose_spec
  rw [hf,← FunctorToTypes.map_comp_apply]
  rfl

end
end Cotorsion.Forcing.DenseSite
