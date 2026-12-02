import WvpCpc.OneRing.Stages
import WvpCpc.OneRing.Corners
import WvpCpc.Precover.Subadditive

namespace Cotorsion.OneRing
open CategoryTheory Opposite Set Classical
universe u
variable {κ : Cardinal.{u}} (G : DirectedGraph.{u})
variable [Fact (Cardinal.aleph0 ≤ κ)]
variable (X : Type u) [AddCommGroup X] [Module (R κ)ᵐᵒᵖ X]

noncomputable def cornerSystem : InverseSets (SmallSets κ G.Vertex) where
  obj s := corner X (Stage.rep G s)
  res h := cornerPull X (Stage.transition G h)
  res_self s v := by dsimp; rw [Stage.transition_self,cornerPull_self]
  res_comp h g v := by dsimp; rw [cornerPull_comp,Stage.transition_comp]

noncomputable def inclusionVector (s : SmallSets κ G.Vertex) : M κ G :=
  delta ⟨Stage.rep G s, Stage.embed G s⟩

omit [Fact (Cardinal.aleph0 ≤ κ)] in
theorem arr_inclusion {A : Graphs κ} {s : SmallSets κ G.Vertex} (a : A ⟶ Stage.rep G s) :
    arr a • inclusionVector G s =
      (delta ⟨A,injComp (graphInj a) (Stage.embed G s)⟩ : Realization (injections κ G)) := by
  exact arr_delta (P := injections κ G) a (Stage.embed G s)

omit [Fact (Cardinal.aleph0 ≤ κ)] in
theorem inclusion_fixed (s : SmallSets κ G.Vertex) : arr (𝟙 (Stage.rep G s)) • inclusionVector G s = inclusionVector G s := by
  rw [arr_inclusion]
  congr 2

omit [Fact (Cardinal.aleph0 ≤ κ)] in
theorem inclusion_restrict {s t : SmallSets κ G.Vertex} (h : s ≤ t) :
    arr (Stage.transition G h) • inclusionVector G t = inclusionVector G s := by
  rw [arr_inclusion]
  congr 2
  exact Subtype.ext (Stage.transition_embed G h)

noncomputable def evaluation (f : (M κ G) →ₗ[(R κ)ᵐᵒᵖ] X) : (cornerSystem (κ := κ) G X).Sections :=
  ⟨fun i => ⟨f (inclusionVector G i),by change arr _ • f _ = _; rw [← f.map_smul,inclusion_fixed]⟩,
    fun _ _ h => Subtype.ext (by change arr _ • f _ = _; rw [← f.map_smul,inclusion_restrict])⟩

namespace Stage
variable {G}
noncomputable def image {c : Graphs κ} (f : Inj ((graphFunctor κ).obj c) G) : SmallSets κ G.Vertex :=
  ⟨range (DirectedGraph.vertexMap f.val),Cardinal.mk_range_le.trans (card_graph c)⟩

omit [Fact (Cardinal.aleph0 ≤ κ)] in
theorem factor_transition {s t : SmallSets κ G.Vertex} (h : s ≤ t) {c : Graphs κ}
    (f : Inj ((graphFunctor κ).obj c) G) (hs : Set.range (DirectedGraph.vertexMap f.val) ⊆ s.val) :
    factor G f s hs ≫ transition G h = factor G f t (hs.trans h) := by
  apply embed_cancel G
  simp [factor_embed]

end Stage

variable {X G}
noncomputable def assign (z : (cornerSystem (κ := κ) G X).Sections) (v : Keys (injections κ G)) : X :=
  (cornerPull X (Stage.factor G v.2 (Stage.image v.2) Subset.rfl) (z.val (Stage.image v.2))).val

theorem assign_factor (z : (cornerSystem (κ := κ) G X).Sections) (v : Keys (injections κ G)) (t : SmallSets κ G.Vertex)
    (ht : (Stage.image v.2).val ⊆ t.val) :
    assign z v = arr (Stage.factor G v.2 t ht) • (z.val t).val := by
  have he := z.prop (Stage.image v.2) t ht
  change cornerPull X _ _ = _ at he
  unfold assign
  rw [← he,cornerPull_comp,Stage.factor_transition]
  rfl

noncomputable def fromSection (z : (cornerSystem (κ := κ) G X).Sections) : (M κ G) →ₗ[(R κ)ᵐᵒᵖ] X :=
  ofBasis (assign z) fun a v => by
    rcases a with ⟨A,B,a⟩
    rcases v with ⟨V,v⟩
    by_cases h : B = V
    · subst V
      simp only [dif_pos rfl,eqToHom_refl,Category.comp_id]
      let v' := injComp (graphInj a) v
      have hs : (Stage.image v').val ⊆ (Stage.image v).val := by
        rintro _ ⟨x,rfl⟩
        exact ⟨DirectedGraph.vertexMap (graphInj a).val x,rfl⟩
      change arr a • assign z ⟨B,v⟩ = assign z ⟨A,v'⟩
      let b := Stage.factor G v (Stage.image v) Subset.rfl
      let c := Stage.factor G v' (Stage.image v) hs
      have he : a ≫ b = c := by
        apply Stage.embed_cancel G
        simp [b,c,Stage.factor_embed,v',injComp]
      calc arr a • assign z ⟨B,v⟩ = arr a • (arr b • (z.val (Stage.image v)).val) := rfl
           _ = arr (a ≫ b) • (z.val (Stage.image v)).val := by rw [← mul_smul,arr_mul]
           _ = arr c • (z.val (Stage.image v)).val := congrArg (fun d => arr d • (z.val (Stage.image v)).val) he
           _ = assign z ⟨A,v'⟩ := (assign_factor z ⟨A,v'⟩ (Stage.image v) hs).symm
    · change arr a • assign z ⟨V,v⟩ = _
      rw [dif_neg h]
      exact corner_smul_wrong X a (cornerPull X (Stage.factor G v (Stage.image v) Subset.rfl) (z.val _)) h

theorem fromSection_inclusion (z : (cornerSystem (κ := κ) G X).Sections) (s : SmallSets κ G.Vertex) :
    fromSection z (inclusionVector G s) = (z.val s).val := by
  unfold fromSection inclusionVector
  refine (ofBasis_delta (P := injections κ G) (X := X) (assign z) _ ⟨Stage.rep G s,Stage.embed G s⟩).trans ?_
  have hs : (Stage.image (Stage.embed G s)).val ⊆ s.val := (Stage.range_embed G s).le
  rw [assign_factor z ⟨Stage.rep G s,Stage.embed G s⟩ s hs]
  have hf : Stage.factor G (Stage.embed G s) s hs = 𝟙 _ := by
    apply Stage.embed_cancel G
    simp [Stage.factor_embed]
  rw [hf]
  exact (z.val s).prop

omit [Fact (Cardinal.aleph0 ≤ κ)] in
theorem hom_ext_inclusion {f g : (M κ G) →ₗ[(R κ)ᵐᵒᵖ] X}
    (he : ∀ s, f (inclusionVector G s) = g (inclusionVector G s)) : f = g := by
  apply realization_ext
  rintro ⟨c,v⟩
  let s := Stage.image v
  let a := Stage.factor G v s Subset.rfl
  have h : arr a • inclusionVector G s = (delta ⟨c,v⟩ : Realization (injections κ G)) := by
    rw [arr_inclusion]
    congr 2
    exact Subtype.ext (Stage.factor_embed G v s Subset.rfl)
  rw [← h]
  exact (f.map_smul (arr a) _).trans ((congrArg (fun x : X => arr a • x) (he s)).trans (g.map_smul (arr a) _).symm)

noncomputable def evaluationEquiv : ((M κ G) →ₗ[(R κ)ᵐᵒᵖ] X) ≃ (cornerSystem (κ := κ) G X).Sections where
  toFun := evaluation G X
  invFun := fromSection
  left_inv _ := hom_ext_inclusion (fun _ => fromSection_inclusion _ _)
  right_inv z := Subtype.ext (funext (fun s => Subtype.ext (fromSection_inclusion z s)))

end Cotorsion.OneRing
