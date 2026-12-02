import WvpCpc.Generic.RelStages
import WvpCpc.Generic.Precover

namespace Cotorsion.Generic.Tower
open CategoryTheory Cardinal Set Opposite OneRing
universe u
variable {S : Type u} {arity : S → ℕ} {κ : Cardinal.{u}} (T : Tower arity κ)

noncomputable abbrev M (j : Ordinal.{u}) := ModuleOf (T.injections (T.obj j))
noncomputable abbrev E (i : Ordinal.{u}) := ModuleOf (T.family i)
noncomputable abbrev K (i : Ordinal.{u}) := kerAug (T.family i)

noncomputable def inclFamily (i : Ordinal.{u}) : T.injections (T.obj i) ⟶ T.family i where
  app _ f := .inl f.val

noncomputable def ι (i : Ordinal.{u}) : T.M i ⟶ T.E i := ModuleCat.ofHom (realizeMap (T.inclFamily i))

theorem ι_injective (i : Ordinal.{u}) : Function.Injective (T.ι i) :=
  realizeMap_injective _ (fun _ _ _ h => Subtype.ext (Sum.inl.inj h))

theorem aug_epi (i : Ordinal.{u}) (c : T.Cᵒᵖ) : Nonempty ((T.family i).obj c) := by
  obtain ⟨j,⟨f⟩⟩ := T.admissible c.unop
  exact ⟨T.restrictF f (T.unique_F i j).some.default⟩

theorem M_card (hκ : ℵ₀ ≤ κ) (j : Ordinal.{u}) : #(T.obj j).Carrier ≤ #(T.M j) := by
  let s (x : (T.obj j).Carrier) : SmallSets κ (T.obj j).Carrier := ⟨{x},by simpa using (Cardinal.one_le_aleph0.trans hκ)⟩
  let f (x : (T.obj j).Carrier) : Keys (T.injections (T.obj j)) := ⟨Stage.rep T j (s x),Stage.embed T j (s x)⟩
  have hr (x : (T.obj j).Carrier) : Set.range (f x).2.val.toFun = {x} := Stage.range_embed T j (s x)
  have hi : Function.Injective f := by
    intro x y eq
    apply Set.singleton_injective
    exact (hr x).symm.trans ((congrArg (fun v : Keys (T.injections (T.obj j)) => Set.range v.2.val.toFun) eq).trans (hr y))
  exact Cardinal.mk_le_of_injective ((Finsupp.single_left_injective (α := Keys (T.injections (T.obj j)))
    (one_ne_zero : (1 : k) ≠ 0)).comp hi)

theorem not_cpc (hκ : ℵ₀ ≤ κ) (orth : ∀ i j : Ordinal.{u}, ExtOrth (T.M j) (T.K i))
    (zero : ∀ i (f : T.M i ⟶ T.K i), f = 0) : ¬ CPC.{u,u} := by
  intro h
  apply no_precover_of_cardinal T.M T.E T.K T.ι (fun i => aug (T.family i)) T.ι_injective
    (fun i => augmentation_shortExact (T.family i) (T.aug_epi i)) orth zero _ (fun A B hp =>
      exists_precover_of_cpc h _ A B hp _)
  intro c
  let i := Order.succ c.ord
  have hle : i ≤ (#(T.obj i).Carrier).ord := (Cardinal.ord_strictMono.comp T.mono_card).le_apply
  exact ⟨i,(Cardinal.ord_lt_ord.mp ((Order.lt_succ _).trans_le hle)).trans_le (T.M_card hκ i)⟩

end Cotorsion.Generic.Tower
