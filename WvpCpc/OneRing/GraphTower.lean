import WvpCpc.OneRing.SmallGraphs
import WvpCpc.OneRing.Presheaf
import WvpCpc.GraphGroups.Factorization

namespace Cotorsion.OneRing
open CategoryTheory Cardinal Set Opposite Classical
universe u
variable {κ : Cardinal.{u}}

abbrev Inj (X Y : DirectedGraph.{u}) := {f : X ⟶ Y // Function.Injective (DirectedGraph.vertexMap f)}

theorem graphFunctor_injective {A B : Graphs κ} (f : A ⟶ B) :
    Function.Injective (DirectedGraph.vertexMap ((graphFunctor κ).map f)) :=
  ((fromSkeleton _).map f).injective

theorem card_graph (A : Graphs κ) : #((graphFunctor κ).obj A).Vertex ≤ κ :=
  (Cardinal.mk_set_le _).trans_eq (Cardinal.mk_out _)

structure GraphTower (κ : Cardinal.{u}) where
  obj : Ordinal.{u} → DirectedGraph.{u}
  hom {i j : Ordinal.{u}} : i ≤ j → (obj j ⟶ obj i)
  le_of_hom {i j : Ordinal.{u}} : (obj j ⟶ obj i) → i ≤ j
  unique_hom {i j : Ordinal.{u}} : Subsingleton (obj j ⟶ obj i)
  mono_card : StrictMono (fun i => #(obj i).Vertex)
  large (i : Ordinal.{u}) : κ < #(obj i).Vertex

theorem graphTower_of_not_wvp (κ : Cardinal.{u}) (h : ¬ WeakVopenka.{u}) : Nonempty (GraphTower κ) := by
  rw [WeakVopenka,not_not] at h
  obtain ⟨H,hf,_⟩ := h
  letI := hf
  obtain ⟨f,hmono,hc,hl⟩ := exists_increasing_subsequence H κ
  exact ⟨{ obj := fun i => H.obj (op (f i))
           hom := fun hij => H.map (homOfLE (hmono.monotone hij)).op
           le_of_hom := fun g => hmono.le_iff_le.mp (le_of_op_hom (H.preimage g))
           unique_hom := ⟨fun a b => by rw [← H.map_preimage a,← H.map_preimage b]; congr 1; apply Subsingleton.elim⟩
           mono_card := hc
           large := hl }⟩

namespace GraphTower
variable (T : GraphTower κ)

abbrev Prior (i : Ordinal.{u}) := Shrink.{u} (Set.Iio i)
noncomputable def prior {i : Ordinal.{u}} (j : Prior i) : Set.Iio i := (equivShrink _).symm j

/-- The summand for H₀ is separate from the summands at earlier positive stages. -/
abbrev F (i : Ordinal.{u}) (X : DirectedGraph.{u}) :=
  (X ⟶ T.obj i) ⊕ (Inj X ((graphFunctor κ).obj (complete κ)) ⊕
    Σ j : Prior i, Inj X (T.obj (prior j).val))

theorem eq_of_inj {i j : Ordinal.{u}} (f : Inj (T.obj j) (T.obj i)) : i = j :=
  le_antisymm (T.le_of_hom f.val) (T.mono_card.le_iff_le.mp (Cardinal.mk_le_of_injective f.prop))

theorem false_of_inj_complete {j : Ordinal.{u}} (f : Inj (T.obj j) ((graphFunctor κ).obj (complete κ))) : False :=
  (not_le_of_gt (T.large j)) ((Cardinal.mk_le_of_injective f.prop).trans (card_graph _))

/-- The graph Hom-set and the earlier injective summands give exactly one global element. -/
theorem unique_F (i j : Ordinal.{u}) : Nonempty (Unique (T.F i (T.obj j))) := by
  classical
  by_cases hij : i ≤ j
  · refine ⟨⟨⟨Sum.inl (T.hom hij)⟩,?_⟩⟩
    rintro (g | (f | ⟨l,f⟩))
    · exact congrArg Sum.inl (@Subsingleton.elim _ T.unique_hom _ _)
    · exact (T.false_of_inj_complete f).elim
    · exact (not_le_of_gt (prior l).prop (hij.trans_eq (T.eq_of_inj f).symm)).elim
  · have hji := lt_of_not_ge hij
    let l : Prior i := equivShrink _ ⟨j,hji⟩
    have hl : (prior l).val = j := congrArg Subtype.val ((equivShrink _).symm_apply_apply _)
    let g : Inj (T.obj j) (T.obj (prior l).val) := hl.symm ▸ (⟨𝟙 _,Function.injective_id⟩ : Inj (T.obj j) (T.obj j))
    refine ⟨⟨⟨Sum.inr (Sum.inr ⟨l,g⟩)⟩,?_⟩⟩
    rintro (f | (f | ⟨b,f⟩))
    · exact (hij (T.le_of_hom f)).elim
    · exact (T.false_of_inj_complete f).elim
    · have he : b = l := (equivShrink _).symm.injective (Subtype.ext ((T.eq_of_inj f).trans hl.symm))
      subst b
      exact congrArg (fun f => Sum.inr (Sum.inr (Sigma.mk l f))) (Subtype.ext (@Subsingleton.elim _ T.unique_hom _ _))

end GraphTower

end Cotorsion.OneRing
