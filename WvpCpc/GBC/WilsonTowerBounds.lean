import WvpCpc.GBC.WilsonTowerEmbedding

namespace Cotorsion.GBC.Wilson
open InternalModule InternalModule.Diagram
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace LocalEmbedding
variable {V W j : M} (J : LocalEmbedding h V W j)
include J

theorem fixed_pair {a b : M} (pu : r (h.opair a b) V) (eq : h.value j (h.opair a b) = h.opair a b) :
    h.value j a = a ∧ h.value j b = b :=
  h.opair_inj ((J.map_pair pu).symm.trans eq)

theorem fixed_carrier {X : Fields M} {p : M} (nu : r (node h X p) V) (eq : h.value j (node h X p) = node h X p) :
    h.value j (X 0) = X 0 := by
  have E := (J.fixed_pair nu eq).1
  have inV := (pair_parts_mem J.source nu).1
  exact (J.fixed_pair (pair_parts_mem J.source inV).1 (J.fixed_pair inV E).1).1

end LocalEmbedding
namespace TowerHistory
variable (R : RankData h) (s : M) {g : M → M} (hg : h.ClassMap g)
variable {B : M → M} (cB : h.ClassMap B)

/-- An ordinal above the heights and all bounds for ranks occurring below a height. -/
def bound (i : M) := R.rank (h.opair (height R s hg i) (h.classImage cB (height R s hg i)))

theorem bound_class : h.ClassMap (bound R s hg cB) :=
  ((height_class R s hg).pair h (h.classMap_classImage cB (height_class R s hg))).comp h R.rank_class

theorem below_bound (i : M) :
    r (height R s hg i) (bound R s hg cB i) ∧ ∀ δ, r δ (height R s hg i) → r (R.rank (B δ)) (bound R s hg cB i) := by
  let γ := height R s hg i
  let A := h.classImage cB γ
  let x := h.opair γ A
  have m : r (h.upair γ A) x := h.mem_upair.2 (Or.inr rfl)
  have rk {z : M} (hz : r z (h.upair γ A)) : r (R.rank z) (R.rank x) :=
    (R.ordinal x).1 _ (R.rank_mem m) _ (R.rank_mem hz)
  have g0 : r (R.rank γ) (R.rank x) := rk (h.mem_upair.2 (Or.inl rfl))
  rw [R.rank_ordinal (show OrdinalIn r γ from R.ordinal _)] at g0
  refine ⟨g0,fun δ hδ => ?_⟩
  exact (R.ordinal x).1 _ (rk (h.mem_upair.2 (Or.inr rfl))) _ (R.rank_mem ((h.mem_classImage cB γ _).2 ⟨δ,hδ,rfl⟩))

include cB in
/-- If the rank bound holds for fixed ordinals, the embedding fixes the members of each fixed record below its height. -/
theorem fixed_elements_of_bound (hw : ModelWVP r classes) (bo : ∀ δ, OrdinalIn r (B δ))
    (small : ∀ δ, OrdinalIn r δ → ∀ {V W j}, LocalEmbedding h V W j → SubsetOf r (R.level (B δ)) V →
      SubsetOf r (R.level (B δ)) W → h.value j δ = δ → ∀ κ, OrdinalIn r κ → r κ V →
        r κ (h.value j κ) → (∀ i, r i κ → h.value j i = i) → r δ κ) :
    ∃ V W j κ δ, LocalEmbedding h V W j ∧ OrdinalIn r κ ∧ κ ≠ h.emptySet ∧ h.successor (h.unionSet κ) ≠ κ ∧
      r κ (h.value j κ) ∧ (∀ i, r i κ → h.value j i = i) ∧ OrdinalIn r δ ∧ δ ≠ h.emptySet ∧
      (∀ i, r i δ → r (h.successor i) δ) ∧ r (R.level δ) V ∧
      r (history h s hg κ) (R.level δ) ∧ SubsetOf r (history h s hg (h.successor κ)) (h.value j (history h s hg κ)) ∧
      (∀ i, r i κ → h.value j s = s ∧ h.value j (g i) = g i) ∧
      ∀ A, r A (R.level (height R s hg κ)) → h.value j A = A → ∀ x, r x A → h.value j x = x := by
  obtain ⟨L,clL,limit⟩ := h.closurePoint_map h.classMap_successor (fun i oi => h.successor_ordinal oi)
  let F (i : M) := L (bound R s hg cB i)
  have core (i : M) := limit (bound R s hg cB i) (R.ordinal _)
  have cF := (bound_class R s hg cB).comp h clL
  obtain ⟨a,oa,closed,step⟩ := embedding_of_modelWVP R s hg hw (b := F) cF (fun i _ => (core i).1)
    (fun i _ => Or.inl ((core i).1.1 _ (core i).2.1 _ (below_bound R s hg cB i).1))
  obtain ⟨S,G,rg,_⟩ := R.rank_graph (R.level_transitive oa)
  obtain ⟨V,W,j,κ,J,sv,va,ok,ka,ne,lim,fix,jk,contains,dv,hd,hist,st⟩ := step (h.opair S G)
  let γ := height R s hg κ
  let D := R.level γ
  have og : OrdinalIn r γ := R.ordinal _
  have tr := R.level_transitive og
  have fa : r (F κ) a := closed κ ka
  have ba := oa.1 _ fa _ (core κ).2.1
  have gf := (core κ).1.1 _ (core κ).2.1 _ (below_bound R s hg cB κ).1
  have ga : r γ a := oa.1 _ fa _ gf
  have fκ (i : M) (hi : r i κ) := fix i ((R.mem_level ok).2 ((R.rank_ordinal (Model.ordinal_mem ok hi)).symm ▸ hi))
  have entry := (mem_history h s hg).2 ⟨κ,(h.mem_successor _ _).2 (Or.inl rfl),rfl⟩
  have kv : r κ V := J.source _ dv _ (pair_parts_mem tr (tr _ hd _ entry)).1
  have bs := pair_parts_mem J.source sv
  let δ := F κ
  have od : OrdinalIn r δ := (core κ).1
  have du : r (R.level δ) V := J.source _ va _ ((R.mem_level oa).2 ((R.rank_level od).symm ▸ fa))
  have dn : δ ≠ h.emptySet := fun e => h.not_mem_empty _ (e ▸ (show r γ δ from gf))
  refine ⟨V,W,j,κ,δ,J,ok,ne,lim,jk,fκ,od,dn,(core κ).2.2,du,R.level_mono od (Or.inl gf) _ hd,hist,st,?_⟩
  intro A ad e x hx
  have ax := R.level_mono oa (Or.inl ga) _ ad
  have rank_fixed := (J.map_rank R va bs.1 bs.2 rg ax).symm
  rw [e] at rank_fixed
  have db := (below_bound R s hg cB κ).2 _ ((R.mem_level og).1 ad)
  rw [R.rank_ordinal (bo _)] at db
  have inc := R.level_mono oa (Or.inl (oa.1 _ ba _ db))
  have rk := small _ (R.ordinal A) J (fun y hy => J.source _ va _ (inc y hy)) (fun y hy => contains _ (inc _ hy)) rank_fixed κ ok kv jk fκ
  exact fix x ((R.mem_level ok).2 (ok.1 _ rk _ (R.rank_mem hx)))

end TowerHistory
end
end Cotorsion.GBC.Wilson
