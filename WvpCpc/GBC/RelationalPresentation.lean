import WvpCpc.GBC.RelationalChartMaps
import WvpCpc.GBC.RelationalModules
import WvpCpc.GBC.MaterialEvaluation

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.StageCharts
open Wilson InverseSystem.Material InternalModule PointedRightAction BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ b : M} (D : T.StageCharts κ)
noncomputable section
open scoped Classical

private def gen (X Y f : M) := Basis.ofArrow h (tag h X Y f)
private theorem gen_class {X Y f : M → M} (cx : h.ClassMap X) (cy : h.ClassMap Y) (cf : h.ClassMap f) :
    h.ClassMap (fun p => gen (h:=h) (X p) (Y p) (f p)) := (cx.pair h (cy.pair h cf)).comp h (Basis.ofArrow_class h)

private theorem gen_mem {X Y f : M} (mx : r X (T.objects κ)) (my : r Y (T.objects κ)) (F : L.InjHom X Y f) :
    r (gen (h:=h) X Y f) (T.category L κ).carrier :=
  (T.category L κ).mem_carrier.2 (Or.inr (Or.inr ⟨_,(T.category L κ).tag_mem.2 ⟨mx,my,F⟩,rfl⟩))

private theorem cases_gen {s : M} (ms : r s (T.category L κ).carrier) :
    s=Basis.zero h ∨ s=Basis.one h ∨ ∃ X, r X (T.objects κ) ∧ ∃ Y, r Y (T.objects κ) ∧ ∃ f,L.InjHom X Y f ∧ s=gen (h:=h) X Y f := by
  rcases (T.category L κ).mem_carrier.1 ms with e|e|⟨g,mg,rfl⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  obtain ⟨X,mx,Y,my,f,F,rfl⟩ := (T.category L κ).mem_arrows.1 mg
  exact Or.inr (Or.inr ⟨X,mx,Y,my,f,F,rfl⟩)

private theorem gen_mul (A B C E a b : M) :
    Basis.mul h (gen (h:=h) C E b) (gen (h:=h) A B a) = if B=C then gen (h:=h) A E (h.compose a b) else Basis.zero h := by
  simp only [gen,Basis.mul_arrows,BoundedGraph.comp,source_tag,target_tag,arrow_tag]

private theorem gen_act (H X Y C a f : M) : (RelationalLanguage.Presheaf.injections L H).act (gen (h:=h) X Y a) (h.opair C f)=
    if Y=C then h.opair X (h.compose a f) else h.emptySet := by
  simp only [gen,RelationalLanguage.Presheaf.act_arrow,source_tag,target_tag,arrow_tag,RelationalLanguage.Presheaf.injections]

def inclusionKey (b U : M) := h.opair (D.rep b U) (D.inc b U)
def identityArrow (b U : M) := gen (h:=h) (D.rep b U) (D.rep b U) (h.identity (h.first (D.rep b U)))
def restrictionArrow (b U V : M) := gen (h:=h) (D.rep b U) (D.rep b V) (D.res b U V)
def imageKey (x : M) := h.range (h.second x)
def factorArrow (b x : M) := gen (h:=h) (h.first x) (D.rep b (imageKey (h:=h) x)) (D.factor b (imageKey (h:=h) x) (h.second x))

theorem inclusionKey_mem (ob : OrdinalIn r b) {U : M} (mu : r U (smallSubsets h (T.obj b) κ)) :
    r (D.inclusionKey b U) ((RelationalLanguage.Presheaf.injections L (T.obj b)).basis (T.objects κ)) :=
  (RelationalLanguage.Presheaf.mem_basis _).2 ⟨_,(D.spec ob mu).member,_,L.mem_injections.2 (D.inc_hom ob mu),rfl⟩

private theorem pair_ne_empty (x y : M) : h.opair x y≠h.emptySet := by
  intro e
  exact h.not_mem_empty (h.upair x x) (e ▸ h.mem_upair.2 (Or.inl (rfl : h.upair x x=h.upair x x)) : r (h.upair x x) h.emptySet)

/-- The generators are the inclusions of the chosen small induced substructures of Hᵦ. -/
def presentation (ob : OrdinalIn r b) :
    PointedRightAction.Presentation ((RelationalLanguage.Presheaf.injections L (T.obj b)).pointed (T.category L κ)) := by
  let G := RelationalLanguage.Presheaf.injections L (T.obj b)
  have inc : h.ClassMap (D.inclusionKey b) := (D.rep_class (h.classMap_const b) h.classMap_id).pair h
    (D.inc_class (h.classMap_const b) h.classMap_id)
  refine ⟨smallSubsets h (T.obj b) κ,SubsetOf r,D.inclusionKey b,inc,fun _ => D.inclusionKey_mem ob,D.identityArrow b,?_,?_,
    D.restrictionArrow b,?_,?_,imageKey,h.classMap_second.comp h h.classMap_range,?_,D.factorArrow b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro U mu
    have m := (D.spec ob mu).member
    exact gen_mem m m (InjHom.id L (T.mem_objects.1 m).2.1)
  · intro U mu
    change G.act _ _=_
    rw [identityArrow,inclusionKey,gen_act,if_pos rfl]
    exact congrArg (h.opair _) (Model.identity_compose_values (D.inc_hom ob mu).func)
  · intro U mu V mv uv
    exact gen_mem (D.spec ob mu).member (D.spec ob mv).member (D.res_hom ob mu mv uv)
  · intro U mu V mv uv
    change G.act _ _=_
    rw [restrictionArrow,inclusionKey,gen_act,if_pos rfl]
    exact congrArg (h.opair _) (D.res_inc ob mu mv uv)
  · intro x mx
    obtain ⟨X,mX,f,mf,rfl⟩ := G.mem_basis.1 mx
    simpa only [imageKey,h.second_pair] using hom_range_small mX (L.mem_injections.1 mf).toHom
  · let ci := h.classMap_second.comp h h.classMap_range
    exact gen_class h.classMap_first (D.rep_class (h.classMap_const b) ci) (D.factor_class (h.classMap_const b) ci h.classMap_second)
  · intro x mx
    obtain ⟨X,mX,f,mf,rfl⟩ := G.mem_basis.1 mx
    have F := L.mem_injections.1 mf
    have mu := hom_range_small mX F.toHom
    simp only [factorArrow,imageKey,h.first_pair,h.second_pair]
    exact gen_mem mX (D.spec ob mu).member (D.factor_hom ob mu (T.mem_objects.1 mX).2.1 F (fun _ m => m))
  · intro x mx
    obtain ⟨X,mX,f,mf,rfl⟩ := G.mem_basis.1 mx
    have F := L.mem_injections.1 mf
    change G.act _ _=_
    simp only [G,factorArrow,imageKey,inclusionKey,h.first_pair,h.second_pair,gen_act,ite_true]
    exact congrArg (h.opair X) (D.factor_expand ob (hom_range_small mX F.toHom) F (fun _ m => m))
  · intro U mu
    simpa only [imageKey,inclusionKey,h.second_pair] using (D.spec ob mu).range_eq
  · intro U mu
    simp only [factorArrow,imageKey,identityArrow,inclusionKey,h.first_pair,h.second_pair,(D.spec ob mu).range_eq,factor,(D.spec ob mu).left]
  · intro s ms x mx e
    obtain ⟨X,_,f,_,rfl⟩ := G.mem_basis.1 mx
    change G.act s (h.opair X f)=h.emptySet at e
    change Basis.mul h _ s=Basis.zero h
    rcases cases_gen ms with rfl|rfl|⟨C,_,Y,_,a,_,rfl⟩
    · exact Basis.mul_zero h _
    · exact (pair_ne_empty X f ((G.act_one _).symm.trans e)).elim
    · rw [gen_act] at e
      have ne : Y≠X := fun e' => pair_ne_empty _ _ ((if_pos e').symm.trans e)
      simp only [factorArrow,imageKey,h.first_pair,h.second_pair,gen_mul,if_neg ne]
  · intro s ms x mx ne
    obtain ⟨X,mX,f,mf,rfl⟩ := G.mem_basis.1 mx
    have F := L.mem_injections.1 mf
    change G.act s (h.opair X f)≠h.emptySet at ne
    change SubsetOf r (imageKey (h:=h) (G.act s (h.opair X f))) (imageKey (h:=h) (h.opair X f)) ∧
      Basis.mul h _ s=Basis.mul h (D.restrictionArrow b (imageKey (h:=h) (G.act s (h.opair X f))) (imageKey (h:=h) (h.opair X f))) (D.factorArrow b (G.act s (h.opair X f)))
    rcases cases_gen ms with rfl|rfl|⟨C,mC,Y,_,a,A,rfl⟩
    · exact (ne (G.zero_act _)).elim
    · have mu := hom_range_small mX F.toHom
      simp only [G.act_one,Basis.mul_one,imageKey,h.second_pair,restrictionArrow,factorArrow,h.first_pair,gen_mul,ite_true,res,factor,(D.spec ob mu).left]
      refine ⟨fun _ m => m,?_⟩
      exact congrArg (gen (h:=h) X _) (Model.compose_identity_values (D.factor_hom ob mu (T.mem_objects.1 mX).2.1 F (fun _ m => m)).func).symm
    · by_cases e : Y=X
      · subst Y
        simp only [G,gen_act,ite_true,imageKey,factorArrow,restrictionArrow,h.first_pair,h.second_pair,gen_mul]
        exact ⟨BoundedGraph.Charts.range_comp_subset (h:=h) A.func F.func,congrArg (gen (h:=h) C _) (D.factor_comp ob mC mX A F)⟩
      · exact (ne ((gen_act (L:=L) (T.obj b) C Y X a f).trans (if_neg e))).elim
end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.StageCharts
