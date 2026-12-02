import WvpCpc.Generic.HomName
import WvpCpc.OneRing.SmallGraphs

namespace Cotorsion.Generic
open CategoryTheory Cardinal Set Ordinal Order Function
universe u
noncomputable section
variable {S : Type u} {arity : S → ℕ}

/-- A relational structure on a subset of the fixed cardinal. -/
structure SmallStructure (arity : S → ℕ) (κ : Cardinal.{u}) where
  vertices : Set κ.out
  rel : ∀ s, (Fin (arity s) → vertices) → Prop

def SmallStructure.obj {κ : Cardinal.{u}} (A : SmallStructure arity κ) : RelStructure.{u} arity := ⟨A.vertices,A.rel⟩

theorem small_iso (X : RelStructure.{u} arity) (κ : Cardinal.{u}) (h : #X.Carrier ≤ κ) :
    ∃ A : SmallStructure arity κ, Nonempty (A.obj ≅ X) := by
  obtain ⟨f⟩ : Nonempty (X.Carrier ↪ κ.out) := h.trans_eq (mk_out κ).symm
  let e := Equiv.ofInjective f f.injective
  let A : SmallStructure arity κ := ⟨range f,fun s t => X.rel s (e.symm ∘ t)⟩
  let a : A.obj ⟶ X := ⟨e.symm,fun _ _ h => h⟩
  let b : X ⟶ A.obj := ⟨e,fun s t h => by change X.rel s (e.symm ∘ (e ∘ t)); simpa [Function.comp_def] using h⟩
  exact ⟨A,⟨⟨a,b,RelStructure.Hom.ext (fun x => e.apply_symm_apply x),RelStructure.Hom.ext (fun x => e.symm_apply_apply x)⟩⟩⟩

namespace Counterexample
variable (T : Counterexample arity)

theorem le_of_hom {i j : Ordinal.{u}} (f : T.obj j ⟶ T.obj i) : i ≤ j :=
  T.le_of_name (HomName.check (P := PUnit.{u+1}) f)

theorem unique_hom {i j : Ordinal.{u}} : Subsingleton (T.obj j ⟶ T.obj i) := by
  constructor
  intro f g
  let h := T.le_of_hom f
  exact RelStructure.Hom.ext (fun x =>
    (T.agree h (HomName.check (P := PUnit.{u+1}) f) (p := PUnit.unit) (x := x) rfl).trans
    (T.agree h (HomName.check (P := PUnit.{u+1}) g) (p := PUnit.unit) (x := x) rfl).symm)

theorem bounded (κ : Cardinal.{u}) : BddAbove {i | #(T.obj i).Carrier ≤ κ} := by
  let I := {i : Ordinal.{u} // #(T.obj i).Carrier ≤ κ}
  choose code eqv using fun i : I => small_iso _ κ i.prop
  have hi : Injective code := by
    intro i j he
    let e := (eqv i).some.symm ≪≫ eqToIso (congrArg SmallStructure.obj he) ≪≫ (eqv j).some
    exact Subtype.ext (le_antisymm (T.le_of_hom e.inv) (T.le_of_hom e.hom))
  letI : Small.{u} I := small_of_injective hi
  exact @Ordinal.bddAbove_of_small {i : Ordinal.{u} | #(T.obj i).Carrier ≤ κ} (inferInstanceAs (Small.{u} I))

theorem exists_larger (κ : Cardinal.{u}) (i : Ordinal.{u}) :
    ∃ j : Ordinal.{u}, i < j ∧ κ < #(T.obj j).Carrier := by
  obtain ⟨b,hb⟩ := T.bounded κ
  let j := succ (max i b)
  exact ⟨j,(le_max_left _ _).trans_lt (lt_succ _),lt_of_not_ge (fun hj =>
    (not_le_of_gt ((le_max_right i b).trans_lt (lt_succ _))) (hb hj))⟩

theorem thin (κ : Cardinal.{u}) : ∃ f : Ordinal.{u} → Ordinal.{u}, StrictMono f ∧
    StrictMono (fun i => #(T.obj (f i)).Carrier) ∧ ∀ i, κ < #(T.obj (f i)).Carrier := by
  let step (i : Ordinal.{u}) (v : ∀ k : Ordinal.{u}, k < i → Ordinal.{u}) :=
    (T.exists_larger (max κ (⨆ k : Iio i, #(T.obj (v k.val k.prop)).Carrier)) (⨆ k : Iio i, v k.val k.prop)).choose
  let f : Ordinal.{u} → Ordinal.{u} := wellFounded_lt.fix step
  have hf (i : Ordinal.{u}) : f i = step i (fun k _ => f k) := WellFounded.fix_eq _ _ _
  have bound (i : Ordinal.{u}) : (⨆ k : Iio i, f k.val) < f i ∧
      max κ (⨆ k : Iio i, #(T.obj (f k.val)).Carrier) < #(T.obj (f i)).Carrier := by
    obtain ⟨h₁,h₂⟩ := (T.exists_larger (max κ (⨆ k : Iio i, #(T.obj (f k.val)).Carrier)) (⨆ k : Iio i, f k.val)).choose_spec
    exact ⟨h₁.trans_eq (hf i).symm,h₂.trans_eq (congrArg (fun k => #(T.obj k).Carrier) (hf i).symm)⟩
  refine ⟨f,fun i j hij => ?_,fun i j hij => ?_,fun i => (le_max_left _ _).trans_lt (bound i).2⟩
  · exact (Ordinal.le_iSup (fun k : Iio j => f k.val) ⟨i,hij⟩).trans_lt (bound j).1
  · exact ((le_ciSup (Cardinal.bddAbove_range (fun k : Iio j => #(T.obj (f k.val)).Carrier)) ⟨i,hij⟩).trans
      (le_max_right _ _)).trans_lt (bound j).2

end Counterexample

structure Tower (arity : S → ℕ) (κ : Cardinal.{u}) extends Counterexample arity where
  mono_card : StrictMono (fun i => #(obj i).Carrier)
  large : ∀ i, κ < #(obj i).Carrier

theorem Counterexample.tower (T : Counterexample arity) (κ : Cardinal.{u}) : Nonempty (Tower arity κ) := by
  obtain ⟨f,hf,hc,hl⟩ := T.thin κ
  exact ⟨{ obj := fun i => T.obj (f i)
           hom := fun h => T.hom (hf.monotone h)
           agree := by
             intro i j h Q _ n p x y e
             exact T.agree (hf.monotone h) n e
           le_of_name := by
             intro i j Q _ _ n
             exact hf.le_iff_le.mp (T.le_of_name n)
           mono_card := hc
           large := hl }⟩

end
end Cotorsion.Generic
