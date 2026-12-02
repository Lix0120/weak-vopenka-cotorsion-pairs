import WvpCpc.Generic.RelCategory
import WvpCpc.Precover.Augmentation

namespace Cotorsion.Generic
open CategoryTheory Cardinal Set Opposite Function OneRing
universe u
noncomputable section
variable {S : Type u} {arity : S → ℕ} {κ : Cardinal.{u}} (T : Tower arity κ)

namespace Stage
variable (j : Ordinal.{u})

def rep (s : SmallSets κ (T.obj j).Carrier) : T.C := (T.rep_exists j s).choose

def iso (s : SmallSets κ (T.obj j).Carrier) : T.structures.obj (rep T j s) ≅ (T.obj j).induced s.val :=
  (T.rep_exists j s).choose_spec.some

def embed (s : SmallSets κ (T.obj j).Carrier) : Generic.Inj (T.structures.obj (rep T j s)) (T.obj j) :=
  Generic.injComp ⟨(iso T j s).hom,iso_injective (iso T j s)⟩ (Tower.incl s.val)

def factorTo {X Y : RelStructure.{u} arity} (f : Generic.Inj X Y) (s : Set Y.Carrier)
    (h : range f.val.toFun ⊆ s) : Generic.Inj X (Y.induced s) :=
  ⟨⟨fun x => ⟨f.val.toFun x,h ⟨x,rfl⟩⟩,fun r t e => f.val.preserve r t e⟩,
    fun _ _ h => f.prop (congrArg Subtype.val h)⟩

def factor {A : T.C} (f : Generic.Inj (T.structures.obj A) (T.obj j)) (s : SmallSets κ (T.obj j).Carrier)
    (hf : range f.val.toFun ⊆ s.val) : A ⟶ rep T j s :=
  T.arrowOf (Generic.injComp (factorTo f s.val hf) ⟨(iso T j s).inv,iso_injective (iso T j s).symm⟩)

theorem factor_embed {A : T.C} (f : Generic.Inj (T.structures.obj A) (T.obj j)) (s : SmallSets κ (T.obj j).Carrier)
    (hf : range f.val.toFun ⊆ s.val) : (T.arrow (factor T j f s hf)).val ≫ (embed T j s).val = f.val := by
  rw [factor,T.arrow_arrowOf]
  simp [Generic.injComp,embed]
  rfl

theorem embed_cancel {A : T.C} {s : SmallSets κ (T.obj j).Carrier} {a b : A ⟶ rep T j s}
    (h : (T.arrow a).val ≫ (embed T j s).val = (T.arrow b).val ≫ (embed T j s).val) : a = b := by
  apply T.arrow_ext
  apply RelStructure.Hom.ext
  intro x
  exact (embed T j s).prop (congrArg (fun g : T.structures.obj A ⟶ T.obj j => g.toFun x) h)

theorem range_embed (s : SmallSets κ (T.obj j).Carrier) : range (embed T j s).val.toFun = s.val := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ((iso T j s).hom.toFun a).prop
  · intro hx
    refine ⟨(iso T j s).inv.toFun ⟨x,hx⟩,?_⟩
    exact congrArg (fun g : (T.obj j).induced s.val ⟶ (T.obj j).induced s.val => (g.toFun ⟨x,hx⟩).val) (iso T j s).inv_hom_id

def transition {s t : SmallSets κ (T.obj j).Carrier} (h : s ≤ t) : rep T j s ⟶ rep T j t :=
  factor T j (embed T j s) t ((range_embed T j s).symm ▸ h)

@[simp] theorem transition_embed {s t : SmallSets κ (T.obj j).Carrier} (h : s ≤ t) :
    (T.arrow (transition T j h)).val ≫ (embed T j t).val = (embed T j s).val := factor_embed _ _ _ _ _

@[simp] theorem transition_self (s : SmallSets κ (T.obj j).Carrier) : transition T j (le_refl s) = 𝟙 _ := by
  apply embed_cancel T j
  simp

theorem transition_comp {s t r : SmallSets κ (T.obj j).Carrier} (h : s ≤ t) (g : t ≤ r) :
    transition T j h ≫ transition T j g = transition T j (h.trans g) := by
  apply embed_cancel T j
  simp

def atVertex (s : SmallSets κ (T.obj j).Carrier) {x : (T.obj j).Carrier} (hx : x ∈ s.val) :=
  (iso T j s).inv.toFun ⟨x,hx⟩

@[simp] theorem embed_atVertex (s : SmallSets κ (T.obj j).Carrier) {x : (T.obj j).Carrier} (hx : x ∈ s.val) :
    (embed T j s).val.toFun (atVertex T j s hx) = x :=
  congrArg (fun g : (T.obj j).induced s.val ⟶ (T.obj j).induced s.val => (g.toFun ⟨x,hx⟩).val) (iso T j s).inv_hom_id

theorem transition_atVertex {s t : SmallSets κ (T.obj j).Carrier} (h : s ≤ t) {x : (T.obj j).Carrier} (hx : x ∈ s.val) :
    (T.arrow (transition T j h)).val.toFun (atVertex T j s hx) = atVertex T j t (h hx) := by
  apply (embed T j t).prop
  change ((T.arrow (transition T j h)).val ≫ (embed T j t).val).toFun _ = _
  rw [transition_embed,embed_atVertex,embed_atVertex]

end Stage

namespace Tower
variable [Fact (ℵ₀ ≤ κ)]

def stageSets (i j : Ordinal.{u}) : InverseSets (SmallSets κ (T.obj j).Carrier) where
  obj s := (T.family i).obj (op (Stage.rep T j s))
  res h := (T.family i).map (Stage.transition T j h).op
  res_self s x := by dsimp only; rw [Stage.transition_self,CategoryTheory.op_id,(T.family i).map_id]; rfl
  res_comp h f x := by dsimp only; rw [← Stage.transition_comp T j h f,op_comp,FunctorToTypes.map_comp_apply]

omit [Fact (ℵ₀ ≤ κ)] in
theorem restrictF_comp {X Y Z : RelStructure.{u} arity} (a : Generic.Inj X Y) (b : Generic.Inj Y Z) {i : Ordinal.{u}}
    (x : T.F i Z) : T.restrictF a (T.restrictF b x) = T.restrictF (Generic.injComp a b) x := by
  rcases x with (f|⟨l,f⟩) <;> simp [restrictF,Generic.injComp]

def stageSection {i j : Ordinal.{u}} (x : T.F i (T.obj j)) : (T.stageSets i j).Sections :=
  ⟨fun s => T.restrictF (Stage.embed T j s) x,fun s t h => by
    change T.restrictF (T.arrow (Stage.transition T j h)) (T.restrictF _ x) = _
    rw [T.restrictF_comp]
    have eqn : Generic.injComp (T.arrow (Stage.transition T j h)) (Stage.embed T j t) = Stage.embed T j s :=
      Subtype.ext (Stage.transition_embed T j h)
    rw [eqn]⟩

def stageBase (i j : Ordinal.{u}) : (T.stageSets i j).Sections := T.stageSection (T.unique_F i j).some.default

end Tower
end
end Cotorsion.Generic
