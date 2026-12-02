import WvpCpc.Colorings.PIDUncountable
import WvpCpc.Colorings.PIDCover
import WvpCpc.Colorings.BooleanCarriers
import WvpCpc.Colorings.BooleanCofinal
import WvpCpc.Colorings.PIdeal
import WvpCpc.Colorings.ForcingCardinal
import WvpCpc.OneRing.Theorem

/-!
For a forcing preorder P, let B = RO(P). A subset name on a ground set D is a
function D → B. For a set name with domain D and Boolean equality, the least
index in each equality class gives a subset name on D
(`Carrier.representatives_cover`, `Carrier.representatives_disjoint`).

In `PIDAt b`, the P-ideal, its members, and the sequence in the second alternative
are names below b. A countable subset has a name for an enumeration by ω
(`CountableAt`). A finite subset is locally in a ground finite set (`FiniteAt`).
-/

namespace Cotorsion.Colorings
open Set Cardinal BooleanNames Cotorsion.Forcing Cotorsion.OneRing
universe u
noncomputable section

theorem BooleanNames.pidAt_iff_carriers {B : Type u} [CompleteBooleanAlgebra B] (a : B) :
    PIDAt a ↔ ∀ (D : Type u) (T : Carrier B D), PIDAtOn a T.representatives := by
  refine ⟨fun h D T => h D T.representatives,fun h D U => ?_⟩
  simpa only [Carrier.representatives_subset] using h D (Carrier.subset U)

namespace Coloring
variable {B D : Type u} [CompleteBooleanAlgebra B] [SemilatticeSup D] (c : Coloring D) {κ : Cardinal.{u}}

theorem forced_cofinal_color {b : B} (hb : b ≠ ⊥) (Z : ℕ → D → B)
    (cov : ∀ x, b ≤ ⨆ i, Z i x)
    (hort : ∀ d ≤ b, ∀ i, ∀ S : D → B, SubsetAt d S (Z i) → c.colorIdeal d S → FiniteAt d S)
    (cc : ChainCondition κ (Pos B × Pos B)) (hk : ℵ₀ ≤ κ) (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) :
    ∃ n d, d ≤ b ∧ d ≠ ⊥ ∧ ∃ H : D → B, (∀ x, d ≤ ⨆ y : Ici x, H y.val) ∧
      ∀ x y, x ≤ y → n < c.c x y → d ⊓ H x ⊓ H y = ⊥ := by
  let H (i n : ℕ) (y : D) := Z i y ⊓ ⨅ x : {x // x ≤ y ∧ n < c.c x y}, (Z i x.val)ᶜ
  let U (k : ℕ) := H k.unpair.1 k.unpair.2
  have cover (x : D) : b ≤ ⨆ k, U k x := by
    apply (le_iff_dense _ _).2
    intro e he en
    obtain ⟨i,hi⟩ := dense_iSup (fun i => Z i x) (he.trans (cov x)) en
    obtain ⟨r,hr,rn,n,hy⟩ := c.forced_bounded_orthogonal (Z i) x
      (fun s hs S => hort s hs i S) (inf_le_left.trans he) hi
    refine ⟨r,hr.trans inf_le_left,rn,le_iSup_of_le (Nat.pair i n) ?_⟩
    simp only [U,Nat.unpair_pair]
    exact le_inf (hr.trans inf_le_right) (le_iInf (fun y => le_compl_iff_disjoint_right.2 (hy y.val y.prop.1 y.prop.2)))
  obtain ⟨k,d,hd,dn,cof⟩ := cofinal_member cc hk upper hb U cover
  refine ⟨k.unpair.2,d,hd,dn,U k,cof,fun x y hxy hn => ?_⟩
  have lower : d ⊓ U k x ⊓ U k y ≤ Z k.unpair.1 x := inf_le_left.trans (inf_le_right.trans inf_le_left)
  have out : d ⊓ U k x ⊓ U k y ≤ (Z k.unpair.1 x)ᶜ := inf_le_right.trans (inf_le_right.trans
    (iInf_le (fun z : {x // x ≤ y ∧ k.unpair.2 < c.c x y} => (Z k.unpair.1 z.val)ᶜ) ⟨x,hxy,hn⟩))
  exact bot_unique (by simpa using le_inf lower out)

theorem bounded_of_forced_pid {b : B} (hb : b ≠ ⊥) (hp : PIDAtOn b (fun _ : D => (⊤ : B)))
    (unc : ∀ e ≤ b, e ≠ ⊥ → ¬ CountableAt e (check (univ : Set κ.out)))
    (cc : ChainCondition κ (Pos B × Pos B)) (hk : ℵ₀ ≤ κ) (upper : ∀ a : Set D, #a ≤ κ → BddAbove a) :
    ∃ (n : ℕ) (H : Set D), IsCofinal H ∧ ∀ x ∈ H, ∀ y ∈ H, x ≤ y → c.c x y ≤ n := by
  let I := c.forcedPIdeal b (ground_bound_countable cc.of_square hk upper)
  obtain ⟨d,hd,dn,alt⟩ := hp b le_rfl I b le_rfl hb
  rcases alt with ⟨Y,_,uncY,hom⟩|⟨Z,_,cov,hort⟩
  · exact (uncY d le_rfl dn (c.forced_countable_of_homogeneous Y hom
      (fun e he => unc e (he.trans hd)) cc.of_square hk upper)).elim
  · obtain ⟨n,q,_,qn,H,cof,bounded⟩ := c.forced_cofinal_color dn Z
      (fun x => by simpa using cov x) hort cc hk upper
    obtain ⟨A,hA,ha⟩ := descend_name c cc upper qn H n cof bounded
    exact ⟨n,A,hA,ha⟩

end Coloring

/-- The PID alternative of Proposition B.1(ii) in Boolean-valued forcing semantics. -/
theorem proposition_B_1_ii_pid (κ : Cardinal.{u}) (hk : ℵ₁ ≤ κ) {P : Type u} [Preorder P]
    (cc : ChainCondition κ (P × P)) {b : RegularOpen P} (hb : b ≠ ⊥) (hp : PIDAt b)
    (unc : ∀ d ≤ b, d ≠ ⊥ → ¬ CountableAt d (check (univ : Set κ.out))) :
    ∀ X : Type u, κ < #X → ¬ ∃ c : ComparablePairs (SmallSets κ X) → ℕ,
      Subadditive _ c ∧ StronglyUnbounded _ c := by
  intro X _
  letI : Fact (ℵ₀ ≤ κ) := ⟨aleph0_le_aleph 1 |>.trans hk⟩
  apply (boundedSubadditive_iff _).mp
  intro f diag sub
  let c : Coloring (SmallSets κ X) := ⟨f,diag,sub⟩
  obtain ⟨n,H,hH,hn⟩ := c.bounded_of_forced_pid hb (hp _ _) unc (square_regularOpen cc) Fact.out (smallSets_upper Fact.out)
  exact ⟨H,hH,n,hn⟩

/-- If a set forcing forces PID below a condition, CPC is equivalent to WVP. -/
theorem wvp_iff_cpc_of_forced_pid {P : Type u} [Preorder P] {b : RegularOpen P}
    (hb : b ≠ ⊥) (hp : PIDAt b) : WeakVopenka.{u} ↔ CPC.{u,u} := by
  obtain ⟨κ,hκ,_,cc,unc⟩ := exists_forcing_cardinal P 0
  exact (theorem_2_1 κ hκ (proposition_B_1_ii_pid κ hκ cc hb hp (fun d _ => unc d))).1

end
end Cotorsion.Colorings
