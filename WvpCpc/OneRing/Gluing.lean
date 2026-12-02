import WvpCpc.OneRing.StageUnion
import WvpCpc.Precover.Augmentation
import WvpCpc.Precover.Support

namespace Cotorsion.OneRing.GraphTower
open CategoryTheory Cardinal Set Opposite DirectedGraph Function
universe u
noncomputable section
variable {κ : Cardinal.{u}} [Fact (ℵ₀ ≤ κ)] (T : GraphTower κ)

def stageSets (i j : Ordinal.{u}) : InverseSets (SmallSets κ (T.obj j).Vertex) where
  obj s := (T.family i).obj (op (Stage.rep (T.obj j) s))
  res h := (T.family i).map (Stage.transition (T.obj j) h).op
  res_self s x := by dsimp only; rw [Stage.transition_self,CategoryTheory.op_id,(T.family i).map_id]; rfl
  res_comp h f x := by dsimp only; rw [← Stage.transition_comp _ h f,op_comp,FunctorToTypes.map_comp_apply]

omit [Fact (ℵ₀ ≤ κ)] in
theorem restrictF_comp {X Y Z : DirectedGraph.{u}} (a : Inj X Y) (b : Inj Y Z) {i : Ordinal.{u}}
    (x : T.F i Z) : T.restrictF a (T.restrictF b x) = T.restrictF (injComp a b) x := by
  rcases x with (x|(x|⟨j,x⟩)) <;> simp [restrictF,injComp,Category.assoc]

def stageSection {i j : Ordinal.{u}} (x : T.F i (T.obj j)) : (T.stageSets i j).Sections :=
  ⟨fun s => T.restrictF (Stage.embed (T.obj j) s) x,fun s t h => by
    change T.restrictF (graphInj (Stage.transition _ h)) (T.restrictF _ x) = _
    rw [T.restrictF_comp]
    have e : injComp (graphInj (Stage.transition (T.obj j) h)) (Stage.embed _ t) = Stage.embed _ s :=
      Subtype.ext (Stage.transition_embed _ h)
    rw [e]⟩

def stageBase (i j : Ordinal.{u}) : (T.stageSets i j).Sections :=
  T.stageSection (T.unique_F i j).some.default

private abbrev Tag (i : Ordinal.{u}) := Option (Option (Prior i))
private def target (i : Ordinal.{u}) : Tag i → DirectedGraph.{u}
  | none => T.obj i
  | some none => (graphFunctor κ).obj (complete κ)
  | some (some l) => T.obj (prior l).val

private abbrev At (i : Ordinal.{u}) (X : DirectedGraph.{u}) (a : Tag i) :=
  {f : X ⟶ T.target i a // a ≠ none → Injective (vertexMap f)}

private def tagged (i : Ordinal.{u}) (X : DirectedGraph.{u}) : T.F i X ≃ Σ a, T.At i X a where
  toFun
    | .inl f => ⟨none,f,fun h => (h rfl).elim⟩
    | .inr (.inl f) => ⟨some none,f.val,fun _ => f.prop⟩
    | .inr (.inr ⟨l,f⟩) => ⟨some (some l),f.val,fun _ => f.prop⟩
  invFun
    | ⟨none,f⟩ => .inl f.val
    | ⟨some none,f⟩ => .inr (.inl ⟨f.val,f.prop (by simp)⟩)
    | ⟨some (some l),f⟩ => .inr (.inr ⟨l,f.val,f.prop (by simp)⟩)
  left_inv x := by rcases x with (f|(f|⟨l,f⟩)) <;> rfl
  right_inv x := by rcases x with ⟨_|(_|l),f⟩ <;> rfl

private def taggedRes {i : Ordinal.{u}} {X Y : DirectedGraph.{u}} (a : Inj X Y) {t : Tag i}
    (f : T.At i Y t) : T.At i X t :=
  ⟨a.val ≫ f.val,fun ht => (f.prop ht).comp a.prop⟩

omit [Fact (ℵ₀ ≤ κ)] in
private theorem tagged_restrict {i : Ordinal.{u}} {X Y : DirectedGraph.{u}} (a : Inj X Y) (f : T.F i Y) :
    T.tagged i X (T.restrictF a f) =
      ⟨(T.tagged i Y f).1,T.taggedRes a (T.tagged i Y f).2⟩ := by
  rcases f with (f|(f|⟨l,f⟩)) <;> rfl

theorem stageSection_surjective (i j : Ordinal.{u}) : Surjective (T.stageSection (i := i) (j := j)) := by
  intro s
  let X := T.obj j
  let D := SmallSets κ X.Vertex
  let G (a : D) := (graphFunctor κ).obj (Stage.rep X a)
  let p (a : D) := T.tagged i (G a) (s.val a)
  let t := (p ⊥).1
  have nat {a b : D} (h : a ≤ b) : p a = ⟨(p b).1,T.taggedRes (graphInj (Stage.transition X h)) (p b).2⟩ := by
    apply (congrArg (T.tagged i (G a)) (s.prop a b h).symm).trans
    exact T.tagged_restrict _ _
  have tag (a : D) : (p a).1 = t := (congrArg Sigma.fst (nat (bot_le (a := a)))).symm
  let f (a : D) : T.At i (G a) t := tag a ▸ (p a).2
  have Eq (a : D) : p a = ⟨t,f a⟩ := by
    apply Sigma.ext (tag a)
    exact (eqRec_heq (tag a) (p a).2).symm
  have coh {a b : D} (h : a ≤ b) :
      T.taggedRes (graphInj (Stage.transition X h)) (f b) = f a := by
    have e := nat h
    rw [Eq a,Eq b] at e
    exact eq_of_heq (Sigma.mk.inj_iff.mp e.symm).2
  obtain ⟨l,hl,hinj⟩ := Stage.glue X (fun a => (f a).val) (fun a b h => congrArg Subtype.val (coh h))
  let l' : T.At i X t := ⟨l,fun ht => hinj (fun a => (f a).prop ht)⟩
  let z := (T.tagged i X).symm ⟨t,l'⟩
  refine ⟨z,Subtype.ext (funext fun a => (T.tagged i (G a)).injective ?_)⟩
  change T.tagged i (G a) (T.restrictF (Stage.embed X a) z) = p a
  rw [T.tagged_restrict,Eq a,show T.tagged i X z = ⟨t,l'⟩ from (T.tagged i X).apply_symm_apply _]
  exact congrArg (Sigma.mk t) (Subtype.ext (hl a))

theorem noPoint (i j : Ordinal.{u}) (a : SmallSets κ (T.obj j).Vertex) :
    let U := T.stageSets i j
    let g := T.stageBase i j
    let P := U.pointedBasis g
    ¬ ∃ f : ∀ s : Ici a, P.B s.val, ∀ s t (h : s ≤ t),
      P.point (show s.val ≤ t.val from h) (f t) = some (f s) := by
  dsimp only
  let U := T.stageSets i j
  let g := T.stageBase i j
  rintro ⟨f,hf⟩
  have cof : IsCofinal (Ici a) := fun d => ⟨d ⊔ a,(show a ≤ d ⊔ a from le_sup_right),le_sup_left⟩
  let v (d) (h : d ∈ Ici a) : U.obj d := (f ⟨d,h⟩).val
  have hv (d) (hd : d ∈ Ici a) (e) (he : e ∈ Ici a) (h : d ≤ e) : U.res h (v e he) = v d hd :=
    (U.point_eq_some g h _ _).mp (hf ⟨d,hd⟩ ⟨e,he⟩ h)
  let s := U.extend cof v hv
  obtain ⟨z,hz⟩ := T.stageSection_surjective i j s
  have ez := (T.unique_F i j).some.uniq z
  have eg : s = g := by rw [← hz,ez]; rfl
  apply (f ⟨a,le_refl a⟩).prop
  exact (U.extend_eq cof v hv a (le_refl a)).symm.trans (congrArg (fun s : U.Sections => s.val a) eg)

end
end Cotorsion.OneRing.GraphTower
