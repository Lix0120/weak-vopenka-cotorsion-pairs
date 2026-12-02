import WvpCpc.GBC.WilsonGraphCode
import WvpCpc.GBC.WilsonOrdinals

namespace Cotorsion.GBC.Wilson
universe u v w
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
variable {n : ℕ} {X : Type v} {Y : Type w}
noncomputable section

/-- A set-coded homomorphism of finite-colored graphs. -/
def IsColoredHom (D E : GraphData n M) (f : M) :=
  IsFunction r D.vertices E.vertices f ∧
  (∀ x y, r (h.opair x y) D.edges → r (h.opair (h.value f x) (h.value f y)) E.edges) ∧
  ∀ i x, r x (D.colors i) → r (h.value f x) (E.colors i)

namespace Presents
variable {h} {A : Colored n X} {B : Colored n Y} {D E : GraphData n M} {c : X → M} {d : Y → M}
variable (P : Presents h A D c) (Q : Presents h B E d)

include P in
private theorem edge_pair (x y : X) : r (h.opair (c x) (c y)) D.edges ↔ A.edge x y := by
  rw [P.edges]; exact ⟨fun ⟨a,b,m,e⟩ => P.injective (h.opair_inj e).1 ▸ P.injective (h.opair_inj e).2 ▸ m,
    fun m => ⟨x,y,m,rfl⟩⟩

include P in
private theorem coded_edge (x y : Vertex n X) :
    r (h.opair (encodeVertex h c x) (encodeVertex h c y)) (graphEdges h D) ↔ Edge A x y := by
  rw [P.edges_iff]
  have inj := encodeVertex_injective (n := n) h P.injective
  exact ⟨fun ⟨a,b,m,e⟩ => inj (h.opair_inj e).1 ▸ inj (h.opair_inj e).2 ▸ m,fun m => ⟨x,y,m,rfl⟩⟩

private theorem encoded_func {f : M} (hf : IsGraphHom r (graphCode h D) (graphCode h E) f) :
    IsFunction r (graphVertices h D) (graphVertices h E) f ∧
      ∀ x y, r (h.opair x y) (graphEdges h D) → r x (graphVertices h D) → r y (graphVertices h D) →
        r (h.opair (h.value f x) (h.value f y)) (graphEdges h E) := by
  obtain ⟨_,_,_,_,e,d,ht,edge⟩ := hf
  obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 e : h.opair _ _ = _)
  obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 d : h.opair _ _ = _)
  exact ⟨ht,fun x y xy hx hy => h.graphEntry_iff.1 (edge _ _ _ _ (h.graphEntry_iff.2 xy)
    (h.entry_value ht hx) (h.entry_value ht hy))⟩

include P in
private theorem encoded_of_func {f : M} (hf : IsFunction r (graphVertices h D) (graphVertices h E) f)
    (edge : ∀ x y : Vertex n X, Edge A x y →
      r (h.opair (h.value f (encodeVertex h c x)) (h.value f (encodeVertex h c y))) (graphEdges h E)) :
      IsGraphHom r (graphCode h D) (graphCode h E) f := by
  refine ⟨_,_,_,_,h.is_opair _ _,h.is_opair _ _,hf,?_⟩
  intro x y a b xy xa yb
  obtain ⟨s,t,st,eq⟩ := (P.edges_iff _).1 (h.graphEntry_iff.1 xy)
  obtain ⟨rfl,rfl⟩ := h.opair_inj eq
  have va := h.value_eq_of_entry hf ((P.vertices_iff _).2 ⟨s,rfl⟩) xa
  have vb := h.value_eq_of_entry hf ((P.vertices_iff _).2 ⟨t,rfl⟩) yb
  exact h.graphEntry_iff.2 (va ▸ vb ▸ edge s t st)

include P Q in
private theorem colored_values {f : M} (hf : IsColoredHom h D E f) :
    ∃ g : X → Y, (∀ x, h.value f (c x) = d (g x)) ∧ (∀ x, B.color (g x) = A.color x) ∧
      ∀ ⦃x y⦄, A.edge x y → B.edge (g x) (g y) := by
  choose g ev using fun x => (Q.vertices _).1 (h.value_mem hf.1 ((P.vertices _).2 ⟨x,rfl⟩))
  refine ⟨g,fun x => (ev x).symm,fun x => ?_,fun x y xy => ?_⟩
  · obtain ⟨z,ze,eq⟩ := (Q.colors _ _).1 (hf.2.2 (A.color x) _ ((P.colors _ _).2 ⟨x,rfl,rfl⟩))
    exact Q.injective ((ev x).trans eq.symm) ▸ ze
  · apply (Q.edge_pair _ _).1
    rw [ev,ev]; exact hf.2.1 _ _ ((P.edge_pair _ _).2 xy)

include P Q in
private theorem plain_values {f : M} (hf : IsGraphHom r (graphCode h D) (graphCode h E) f) :
    ∃ g : X → Y, (∀ i : Marker n, h.value f (markVertex h i) = markVertex h i) ∧
      (∀ x, h.value f (dataVertex h (c x)) = dataVertex h (d (g x))) ∧ (∀ x, B.color (g x) = A.color x) ∧
      ∀ ⦃x y⦄, A.edge x y → B.edge (g x) (g y) := by
  obtain ⟨ht,edge⟩ := encoded_func hf
  choose k val using fun x => (Q.vertices_iff _).1 (h.value_mem ht ((P.vertices_iff _).2 ⟨x,rfl⟩))
  have he {x y : Vertex n X} (xy : Edge A x y) : Edge B (k x) (k y) := by
    apply (Q.coded_edge _ _).1
    rw [val,val]
    exact edge _ _ ((P.coded_edge x y).2 xy) ((P.vertices_iff _).2 ⟨x,rfl⟩) ((P.vertices_iff _).2 ⟨y,rfl⟩)
  obtain ⟨g,data,col,arr⟩ := restrict_hom A B k he
  exact ⟨g,fun i => (val (.inl i)).symm.trans (congrArg (encodeVertex h d) (fixes_markers A B k he i)),
    fun x => (val (.inr x)).symm.trans (congrArg (encodeVertex h d) (data x)),col,arr⟩

private def Matches (f F : M) : Prop :=
  (∀ i : Marker n, h.value F (markVertex h i) = markVertex h i) ∧
  ∀ x, r x D.vertices → h.value F (dataVertex h x) = dataVertex h (h.value f x)

include P in
private theorem plain_unique {f F G : M} (pf : IsGraphHom r (graphCode h D) (graphCode h E) F)
    (pg : IsGraphHom r (graphCode h D) (graphCode h E) G) (hf : Matches (h := h) (D := D) f F) (hg : Matches (h := h) (D := D) f G) : F = G := by
  apply h.function_ext (encoded_func pf).1 (encoded_func pg).1
  intro z hz; obtain ⟨v,rfl⟩ := (P.vertices_iff _).1 hz
  cases v with
  | inl i => exact (hf.1 i).trans (hg.1 i).symm
  | inr x => exact (hf.2 _ ((P.vertices _).2 ⟨x,rfl⟩)).trans (hg.2 _ ((P.vertices _).2 ⟨x,rfl⟩)).symm

private theorem colored_unique {f g F : M} (cf : IsColoredHom h D E f) (cg : IsColoredHom h D E g)
    (hf : Matches (h := h) (D := D) f F) (hg : Matches (h := h) (D := D) g F) : f = g := by
  apply h.function_ext cf.1 cg.1
  exact fun x hx => (h.opair_inj ((hf.2 x hx).symm.trans (hg.2 x hx))).2

include P Q in
private theorem restrict_internal {F : M} (H : IsGraphHom r (graphCode h D) (graphCode h E) F) :
    ∃ f, IsColoredHom h D E f ∧ Matches (h := h) (D := D) f F := by
  obtain ⟨g,fix,ev,col,arr⟩ := plain_values P Q H
  let val (x : M) := h.second (h.value F (dataVertex h x))
  have valC : h.ClassMap val := (Model.ClassMap.apply h (h.classMap_const F)
    ((h.classMap_const _).pair h h.classMap_id)).comp h h.classMap_second
  obtain ⟨_,f,hf,defn,_⟩ := valC.onSet h D.vertices
  have e (x : X) : h.value f (c x) = d (g x) := (defn _ ((P.vertices _).2 ⟨x,rfl⟩)).trans ((congrArg h.second (ev x)).trans (h.second_pair _ _))
  refine ⟨f,⟨h.IsFunction_of_values hf (fun x hx => ?_),fun x y xy => ?_,fun i y hy => ?_⟩,⟨fix,fun x hx => ?_⟩⟩
  · obtain ⟨x,rfl⟩ := (P.vertices _).1 hx; exact (Q.vertices _).2 ⟨g x,(e x).symm⟩
  · obtain ⟨i,j,ij,eq⟩ := (P.edges _).1 xy
    obtain ⟨rfl,rfl⟩ := h.opair_inj eq
    rw [e,e]; exact (Q.edge_pair _ _).2 (arr ij)
  · obtain ⟨x,xi,rfl⟩ := (P.colors _ _).1 hy; exact (Q.colors _ _).2 ⟨g x,(col x).trans xi,(e x).symm⟩
  · obtain ⟨x,rfl⟩ := (P.vertices _).1 hx; exact (ev x).trans (congrArg (dataVertex h) (e x).symm)

include P Q in
private theorem extend_internal {f : M} (H : IsColoredHom h D E f) :
    ∃ F, IsGraphHom r (graphCode h D) (graphCode h E) F ∧ Matches (h := h) (D := D) f F := by
  classical
  obtain ⟨g,ev,col,arr⟩ := colored_values P Q H
  let val (z : M) := if h.first z = h.emptySet then z else dataVertex h (h.value f (h.second z))
  have cls : h.ClassMap val := Model.ClassMap.ite h (h.classMap_first.equalizer h (h.classMap_const h.emptySet)) h.classMap_id
    ((h.classMap_const _).pair h (Model.ClassMap.apply h (h.classMap_const f) h.classMap_second))
  obtain ⟨_,F,hF,defn,_⟩ := cls.onSet h (graphVertices h D)
  have zero : h.successor h.emptySet ≠ h.emptySet := fun b => h.not_mem_empty _ (b ▸ (h.mem_successor _ _).2 (Or.inl rfl))
  have idata (x : M) : val (dataVertex h x) = dataVertex h (h.value f x) := by simp [val,dataVertex,zero]
  have mark (i : Marker n) : val (markVertex h i) = markVertex h i := by simp [val,markVertex]
  have eval (z : Vertex n X) : h.value F (encodeVertex h c z) = encodeVertex h d (Sum.map id g z) := by
    rw [defn _ ((P.vertices_iff _).2 ⟨z,rfl⟩)]
    cases z with
    | inl i => exact mark i
    | inr x => exact (idata _).trans (congrArg (dataVertex h) (ev x))
  refine ⟨F,encoded_of_func P (h.IsFunction_of_values hF (fun z hz => ?_)) (fun x y xy => ?_),⟨fun i => eval (.inl i),fun x hx => ?_⟩⟩
  · obtain ⟨x,rfl⟩ := (P.vertices_iff _).1 hz; exact (Q.vertices_iff _).2 ⟨_,(eval x).symm⟩
  · rw [eval,eval]; exact (Q.coded_edge _ _).2 (extend_hom A B g col arr xy)
  · obtain ⟨x,rfl⟩ := (P.vertices _).1 hx; exact (eval (.inr x)).trans (congrArg (dataVertex h) (ev x).symm)

/-- In every GBC model the plain graph code gives a bijection on the internal homomorphism sets. -/
def homEquiv (P : Presents h A D c) (Q : Presents h B E d) :
    {f : M // IsColoredHom h D E f} ≃ {F : M // IsGraphHom r (graphCode h D) (graphCode h E) F} where
  toFun f := ⟨(extend_internal P Q f.2).choose,(extend_internal P Q f.2).choose_spec.1⟩
  invFun F := ⟨(restrict_internal P Q F.2).choose,(restrict_internal P Q F.2).choose_spec.1⟩
  left_inv f := Subtype.ext (colored_unique (restrict_internal P Q (extend_internal P Q f.2).choose_spec.1).choose_spec.1
    f.2 (restrict_internal P Q (extend_internal P Q f.2).choose_spec.1).choose_spec.2 (extend_internal P Q f.2).choose_spec.2)
  right_inv F := Subtype.ext (plain_unique P (extend_internal P Q (restrict_internal P Q F.2).choose_spec.1).choose_spec.1
    F.2 (extend_internal P Q (restrict_internal P Q F.2).choose_spec.1).choose_spec.2 (restrict_internal P Q F.2).choose_spec.2)

end Presents

/-- Wilson's nontrivial morphism on closure stages for a diagram of internal colored incidence graphs.
Only the object map is required to be a class of the model. -/
theorem nontrivial_colored_of_modelWVP (hw : ModelWVP r classes) {f : M → M} (hf : h.ClassMap f)
    (fo : ∀ a, OrdinalIn r a → OrdinalIn r (f a)) {U : M → Type v} (A : ∀ a, Colored n (U a))
    (D : M → GraphData n M) (c : ∀ a, U a → M) (P : ∀ a, Presents h (A a) (D a) (c a))
    (v : h.ClassMap (fun a => (D a).vertices)) (e : h.ClassMap (fun a => (D a).edges))
    (s : ∀ i, h.ClassMap (fun a => (D a).colors i)) (π : M → M → M)
    (hom : ∀ a b, OrdinalIn r a → OrdinalIn r b → r a b ∨ a = b → IsColoredHom h (D b) (D a) (π a b)) :
    ∃ a b q, OrdinalIn r a ∧ OrdinalIn r b ∧ (∀ i, r i a → r (f i) a) ∧ (∀ i, r i b → r (f i) b) ∧
      IsColoredHom h (D b) (D a) q ∧ ∀ _ : r a b ∨ a = b, q ≠ π a b := by
  classical
  let B (a b : M) := (P b).homEquiv (P a)
  let p (a b : M) := if eq : IsColoredHom h (D b) (D a) (π a b) then (B a b ⟨_,eq⟩).1 else h.emptySet
  have bond (a b : M) (oa : OrdinalIn r a) (ob : OrdinalIn r b) (ab : r a b ∨ a = b) :
      IsGraphHom r (graphCode h (D b)) (graphCode h (D a)) (p a b) := by
    rw [show p a b = _ from dif_pos (hom a b oa ob ab)]; exact (B a b _).2
  obtain ⟨a,b,z,oa,ob,ca,cb,graph,ne⟩ := h.nontrivial_at_closure_points hw hf fo
    (classMap_graphCode h v e s) (fun a _ => (P a).graph) p bond
  let t := (B a b).symm ⟨z,graph⟩
  refine ⟨a,b,t.1,oa,ob,ca,cb,t.2,fun ab eq => ne ab ?_⟩
  have H : t = ⟨π a b,hom a b oa ob ab⟩ := Subtype.ext eq
  rw [show p a b = _ from dif_pos (hom a b oa ob ab)]
  exact (congrArg Subtype.val ((B a b).apply_symm_apply ⟨z,graph⟩)).symm.trans (congrArg (fun x => (B a b x).1) H)

end
end Cotorsion.GBC.Wilson
