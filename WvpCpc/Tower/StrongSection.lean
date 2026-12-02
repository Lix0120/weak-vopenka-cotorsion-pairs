import WvpCpc.Tower.ReflectedValue

namespace Cotorsion.InverseSystem.Material
open Order Wilson
universe u
noncomputable section
variable {S : Type u} [Ring S] {A : Ordinal.{u} → Type u}
  [∀ α, AddCommGroup (A α)] [∀ α, Module S (A α)] (T : InverseSystem S A)
  {κ β : Ordinal.{u}} (w : StrongWitness (towerClass T) κ β)

private theorem fixed_elements {D : Type u} (hD : J w (carrier D) = carrier D)
    (hb : (carrier D).rank < height T κ) (hj : ordinalSet (height T κ) ∈ J w (ordinalSet κ))
    (x : D) : J w (element x) = element x := by
  have he : Ordinal.type (@WellOrderingRel D) < height T κ := by
    simpa only [carrier,rank_ordinalSet] using hb
  exact fixed_ordinal w ((Ordinal.typein_lt_type _ x).trans (small_of_fixed T w hD he hj))

theorem fixed_below (hb : height T κ ≤ β) (hj : ordinalSet (height T κ) ∈ J w (ordinalSet κ))
    {i : Ordinal.{u}} (hi : i < κ) (x : A i) : J w (element x) = element x := by
  have h := J_field_of_fixed T w (fixed_stage T w hb hi) 0
  rw [field_carrier] at h
  exact fixed_elements T w h (carrier_lt_height T ⟨i,hi.le.trans (le_succ κ)⟩) hj x

theorem fixed_scalar (hb : height T κ ≤ β) (hj : ordinalSet (height T κ) ∈ J w (ordinalSet κ))
    (r : S) : J w (element r) = element r := by
  have h := J_field_of_fixed T w (fixed_stage T w hb (critical_limit w).bot_lt) 4
  rw [field_scalars] at h
  exact fixed_elements T w h (scalar_lt_height T κ) hj r

private theorem index_mem (hj : ordinalSet (height T κ) ∈ J w (ordinalSet κ)) :
    ordinalSet (succ κ) ∈ J w (ordinalSet (succ κ)) :=
  (J_mem_succ w _ _).mpr (.inl ((J_ordinal_transitive T w κ).mem_trans
    (ordinalSet_mem_iff.mpr (succ_lt_height T κ)) hj))

/-- The projection of the image of x at κ+1 in the reflected tower. -/
def projected (x : A κ) : ZFSet.{u} :=
  value w (ordinalSet (succ κ)) (fun i => element (T.map i.prop x))

theorem projected_eq (hj : ordinalSet (height T κ) ∈ J w (ordinalSet κ)) (x : A κ) :
    projected T w x = app (app (J w (restrictions T κ)) (ordinalSet (succ κ))) (J w (element x)) := by
  let t := ordinalSet (succ κ)
  have ht := index_mem T w hj
  change value w t _ = _
  calc
    _ = value w t (fun i => app (app (restrictions T κ) (ordinalSet i.val)) (element x)) :=
      congrArg _ (funext fun i => (app_restrictions T i.prop x).symm)
    _ = _ := by rw [value_app w ht, value_app w ht (fun _ => restrictions T κ) (fun i => ordinalSet i.val),
      value_const w ht,value_index w ht,value_const w ht]

/-- The calculation with q at κ+1 when the lower stage elements and scalars are fixed. -/
theorem section_of_fixed_elements (hb : height T κ ≤ β) (ht' : ordinalSet (succ κ) ∈ J w (ordinalSet (succ κ)))
    (hlower : ∀ (i : Ordinal.{u}), i < κ → ∀ x : A i, J w (element x) = element x)
    (hscalar : ∀ r : S, J w (element r) = element r)
    (hc : Function.Injective (T.toLimit κ)) :
    ∃ s : A κ →ₗ[S] A (succ κ), (T.map (le_succ κ)).comp s = LinearMap.id := by
  let t := ordinalSet (succ κ)
  have ht : t ∈ J w (ordinalSet (succ κ)) := ht'
  let a (i : Set.Iic κ) := stage T i.val
  let v (x : A κ) (i : Set.Iic κ) := element (T.map i.prop x)
  have ha : value w t a = stage T (succ κ) := agreement T w hb le_rfl ht
  have hfield (n : ℕ) : value w t (fun i => field (a i) n) = field (stage T (succ κ)) n :=
    (value_field w ht a n).trans (congrArg (fun z => field z n) ha)
  have belongs (x : A κ) : value w t (v x) ∈ carrier (A (succ κ)) := by
    rw [← field_carrier T (succ κ),← hfield]
    apply value_mem w ht
    intro i
    rw [show field (a i) 0 = carrier (A i.val) from field_carrier T i.val]
    exact mem_carrier.mpr ⟨_,rfl⟩
  choose s hs using fun x => mem_carrier.mp (belongs x)
  have add (x y : A κ) : s (x+y) = s x + s y := by
    apply element_injective
    rw [hs]
    calc
      _ = value w t (fun i => app (app (field (a i) 1) (v x i)) (v y i)) :=
        congrArg _ (funext fun i => by
          rw [show field (a i) 1 = _ from field_add T i.val,app_binary]
          exact congrArg element (map_add (T.map i.prop) x y))
      _ = app (app (field (stage T (succ κ)) 1) (element (s x))) (element (s y)) := by
        rw [value_app w ht,value_app w ht,hfield,← hs,← hs]
      _ = _ := by rw [field_add,app_binary]
  have smul (r : S) (x : A κ) : s (r • x) = r • s x := by
    apply element_injective
    rw [hs]
    calc
      _ = value w t (fun i => app (app (field (a i) 2) (element r)) (v x i)) :=
        congrArg _ (funext fun i => by
          rw [show field (a i) 2 = _ from field_smul T i.val,app_binary]
          exact congrArg element (map_smul (T.map i.prop) r x))
      _ = app (app (field (stage T (succ κ)) 2) (element r)) (element (s x)) := by
        rw [value_app w ht,value_app w ht (fun i => field (a i) 2) (fun _ => element r),
          hfield,value_const w ht,hscalar,← hs]
      _ = _ := by rw [field_smul,app_binary]
  let L : A κ →ₗ[S] A (succ κ) := ⟨⟨s,add⟩,smul⟩
  refine ⟨L,LinearMap.ext fun x => hc (Subtype.ext (funext fun ξ => ?_))⟩
  let i := ξ.val
  let hi : i < κ := ξ.prop
  have hfix := fixed_ordinal w hi
  have hmem : J w (ordinalSet i) ∈ t := hfix.symm ▸ (ordinalSet_mem_iff.mpr (hi.trans (lt_succ κ)))
  have he := value_tail w ht
    (fun k => app (app (field (a k) 3) (ordinalSet i)) (v x k))
    (fun _ => element (T.map hi.le x)) (by
      intro k hk
      change app (app (field (a k) 3) (ordinalSet i)) (v x k) = element (T.map hi.le x)
      rw [show field (a k) 3 = _ from field_restrict T k.val,
        show app (app (restrictions T k.val) (ordinalSet i)) (v x k) = _ from app_restrictions T hk.le (T.map k.prop x)]
      exact congrArg element (DFunLike.congr_fun (T.map_comp hk.le k.prop) x)) hmem
  rw [value_app w ht,value_app w ht (fun k => field (a k) 3) (fun _ => ordinalSet i),
    hfield,value_const w ht,hfix,← hs,field_restrict,app_restrictions T (hi.le.trans (le_succ κ)),
    value_const w ht,hlower i hi] at he
  change T.map hi.le (T.map (le_succ κ) (s x)) = T.map hi.le x
  exact (DFunLike.congr_fun (T.map_comp hi.le (le_succ κ)) (s x)).trans (element_injective he)

/-- A section at the critical point from the successor-height C-strong embedding in Theorem 1.1. -/
theorem section_of_strongWitness (hb : height T κ ≤ β) (hj : ordinalSet (height T κ) ∈ J w (ordinalSet κ))
    (hc : Function.Injective (T.toLimit κ)) :
    ∃ s : A κ →ₗ[S] A (succ κ), (T.map (le_succ κ)).comp s = LinearMap.id :=
  section_of_fixed_elements T w hb (index_mem T w hj) (fun _ hi => fixed_below T w hb hj hi)
    (fixed_scalar T w hb hj) hc

/-- The tower conclusion of Theorem 1.1(2) from the successor-height form of Ord is Woodin. -/
theorem section_of_successor_strength
    (hW : ∀ C : Set ZFSet.{u}, ∃ δ : Ordinal.{u}, ∀ γ : Ordinal.{u},
      ∃ j : StrongWitness C δ (succ γ), ordinalSet (succ γ) ∈ (j.j (ordinalSet δ)).val)
    (hc : ∀ δ, IsSuccLimit δ → Function.Injective (T.toLimit δ)) :
    ∃ δ : Ordinal.{u}, ∃ s : A δ →ₗ[S] A (succ δ), (T.map (le_succ δ)).comp s = LinearMap.id := by
  obtain ⟨δ,H⟩ := hW (towerClass T)
  obtain ⟨j,hj⟩ := H (height T δ)
  have hm : ordinalSet (height T δ) ∈ J j (ordinalSet δ) :=
    (J_ordinal_transitive T j δ).mem_trans (ordinalSet_mem_iff.mpr (lt_succ _)) hj
  exact ⟨δ,section_of_strongWitness T j (le_succ _) hm (hc δ (critical_limit j))⟩

end
end Cotorsion.InverseSystem.Material
