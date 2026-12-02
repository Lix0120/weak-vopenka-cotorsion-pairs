import WvpCpc.GBC.WilsonProjectionFormula

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material InternalModule AlgebraFormula
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {D : M} (L : ClosedDomain h D)
include L

private theorem inside_function (ρ : ℕ → M) (ha : r (ρ 0) D) (hb : r (ρ 1) D) (hf : r (ρ 2) D) :
    inside h D AlgebraFormula.function ρ ↔ IsFunction r (ρ 0) (ρ 1) (ρ 2) := by
  simp only [AlgebraFormula.function,functionTo,SetFormula.allIn,SetFormula.exIn,inside,var,SetTerm.interpret,Function.update]
  simp
  constructor
  · rintro ⟨P,E⟩
    refine ⟨fun p hp => ?_,fun a ma => ?_⟩
    · obtain ⟨x,_,hx,y,_,hy,eq⟩ := P p (L.trans _ hf _ hp) hp
      exact ⟨x,y,hx,hy,h.ordered_iff.2 eq⟩
    · obtain ⟨y,_,ent,uniq⟩ := E a (L.trans _ ha _ ma) ma
      exact ⟨y,h.graphEntry_iff.2 ent,fun z ez => uniq z (pair_parts_mem (h:=h) L.trans (L.trans _ hf _ (h.graphEntry_iff.1 ez))).2 (h.graphEntry_iff.1 ez)⟩
  · intro F
    refine ⟨fun p _ hp => ?_,fun x _ mx => ?_⟩
    · obtain ⟨a,b,ma,mb,e⟩ := F.1 p hp
      exact ⟨a,L.trans _ ha _ ma,ma,b,L.trans _ hb _ mb,mb,h.ordered_iff.1 e⟩
    · obtain ⟨y,ey,uy⟩ := F.2 x mx
      exact ⟨y,(pair_parts_mem (h:=h) L.trans (L.trans _ hf _ (h.graphEntry_iff.1 ey))).2,h.graphEntry_iff.1 ey,fun z _ ez => uy z (h.graphEntry_iff.2 ez)⟩

private theorem linear_ctx (ρ : ℕ → M) (hρ : ∀ i,r (ρ i) D) :
    inside h D AlgebraFormula.linear ρ ↔ Linear h (ρ 0) ![ρ 1,ρ 2,ρ 3,ρ 4] ![ρ 5,ρ 6,ρ 7,ρ 8] (ρ 9) := by
  let η := fun (i : ℕ) => ([ρ 1,ρ 5,ρ 9][i]?).getD (ρ 0)
  have F := inside_function L η (hρ 1) (hρ 5) (hρ 9)
  simp only [linear,conjunction,forallIn,SetFormula.allIn,SetFormula.call,inside,SetTerm.interpret,bin,var,Function.update,List.getElem?_cons_zero]
  simp
  change (inside h D AlgebraFormula.function _ ∧ _) ↔ _
  constructor
  · rintro ⟨f,ad,sm⟩
    exact ⟨F.1 f,fun x hx y hy => ad x (L.trans _ (hρ 1) _ hx) hx y (L.trans _ (hρ 1) _ hy) hy,
      fun a ha x hx => sm a (L.trans _ (hρ 0) _ ha) ha x (L.trans _ (hρ 1) _ hx) hx⟩
  · intro f
    exact ⟨F.2 f.func,fun x _ hx y _ hy => f.map_add x hx y hy,fun a _ ha x _ hx => f.map_smul a ha x hx⟩

open InternalModule.Diagram

/-- Linearity of the projections from X and compatibility with every earlier row. -/
def ProjectionLaw (h : Model r classes) (D H k s : M) (X : Fields M) (F : M) : Prop :=
  ∀ b,r b k → ∀ Y : Fields M,(∀ i,r (Y i) D) → ∀ T,r T D → r (h.opair b (h.opair s (node h Y T))) H →
    Linear h s X Y (h.value F b) ∧ ∀ i,r i b → ∀ y,r y (X 0) →
      h.value (h.value T i) (h.value (h.value F b) y) = h.value (h.value F i) y

private def linF : SetFormula 0 := AlgebraFormula.linear.call
  ([var 2] ++ fields 3 ++ fields 10 ++ [Expr.app (var 7) (var 9)])

private theorem linF_iff (ρ : ℕ → M) (hρ : ∀ i,r (ρ i) D) :
    inside h D linF ρ ↔ Linear h (ρ 2) ![ρ 3,ρ 4,ρ 5,ρ 6] ![ρ 10,ρ 11,ρ 12,ρ 13] (h.value (ρ 7) (ρ 9)) := by
  let args := [var 2] ++ fields 3 ++ fields 10 ++ [Expr.app (var 7) (var 9)]
  let η := fun (i : ℕ) => SetTerm.interpret h (args[i]?.getD (var 0)) ρ
  exact linear_ctx L η (fun i => L.eval_mem _ ρ hρ)

private def projectionF : SetFormula 0 :=
  let leg a b := Expr.app (var a) (var b)
  .allIn 9 (var 1) (all4 10 (.all 14 ((SetFormula.mem (.pair (var 9) (.pair (var 2) (.pair (moduleCode 10) (var 14)))) (var 0)).imp
    (linF.conj (.allIn 15 (var 9) (.allIn 16 (var 3) (.eq (.app (leg 14 15) (.app (leg 7 9) (var 16))) (.app (leg 7 15) (var 16)))))))))

private def env (H k s : M) (X : Fields M) (F : M) : ℕ → M :=
  fun i => [H,k,s,X 0,X 1,X 2,X 3,F][i]?.getD H

omit L in
private theorem env_mem {H k s F : M} {X : Fields M} (hH : r H D) (hk : r k D) (hs : r s D)
    (hX : ∀ i,r (X i) D) (hF : r F D) (i : ℕ) : r (env H k s X F i) D := by
  rcases i with _|_|_|_|_|_|_|_|_ <;> first | exact hH | exact hk | exact hs | exact hF | exact hX 0 | exact hX 1 | exact hX 2 | exact hX 3

private theorem projection_iff {H k s F : M} {X : Fields M} (hH : r H D) (hk : r k D) (hs : r s D)
    (hX : ∀ i,r (X i) D) (hF : r F D) :
    inside h D projectionF (env H k s X F) ↔ ProjectionLaw h D H k s X F := by
  let ρ := env H k s X F
  let v (b a z p m T : M) := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ρ 9 b) 10 a) 11 z) 12 p) 13 m) 14 T
  have sub {f : ℕ → M} {y : M} (hf : ∀ i,r (f i) D) (hy : r y D) (i t : ℕ) : r (Function.update f i y t) D := by
    by_cases e : t = i
    · subst t; simpa using hy
    · simpa [Function.update_of_ne e] using hf t
  have lin (b a z p m T : M) (hb : r b D) (ha : r a D) (hz : r z D) (hp : r p D) (hm : r m D) (ht : r T D) :=
    linF_iff L (v b a z p m T) (sub (sub (sub (sub (sub (sub (env_mem hH hk hs hX hF) hb 9) ha 10) hz 11) hp 12) hm 13) ht 14)
  have ex (b a z p m T : M) (hb : r b D) (ha : r a D) (hz : r z D) (hp : r p D) (hm : r m D) (ht : r T D) :
      inside h D linF (v b a z p m T) ↔ Linear h s X ![a,z,p,m] (h.value F b) := by
    have e : ![X 0,X 1,X 2,X 3] = X := by funext i; fin_cases i <;> rfl
    rw [lin b a z p m T hb ha hz hp hm ht]
    change Linear h s ![X 0,X 1,X 2,X 3] _ _ ↔ _
    rw [e]; rfl
  change inside h D projectionF ρ ↔ _
  simp only [projectionF,all4,SetFormula.allIn,inside,SetTerm.interpret,moduleCode,var]
  constructor
  · intro A b hb Y hY T ht tag
    have u := L.trans _ hk _ hb
    obtain ⟨lin,comm⟩ := A b u hb (Y 0) (hY 0) (Y 1) (hY 1) (Y 2) (hY 2) (Y 3) (hY 3) T ht tag
    have four : ![Y 0,Y 1,Y 2,Y 3] = Y := by funext i; fin_cases i <;> rfl
    exact ⟨four ▸ (ex _ _ _ _ _ _ u (hY 0) (hY 1) (hY 2) (hY 3) ht).1 lin,fun i hi y hy => comm i (L.trans _ u _ hi) hi y (L.trans _ (hX 0) _ hy) hy⟩
  · intro A b u hb a ha z hz p hp m hm T ht tag
    have hY (i : Fin 4) : r (![a,z,p,m] i) D := by fin_cases i <;> assumption
    obtain ⟨l,e⟩ := A b hb ![a,z,p,m] hY T ht tag
    exact ⟨(ex b a z p m T u ha hz hp hm ht).2 l,fun i _ hi y _ hy => e i hi y hy⟩

theorem LocalEmbedding.transfer_projection {V W j : M} (J : LocalEmbedding h V W j) (dV : r D V)
    {H k s F : M} {X : Fields M} (hH : r H D) (hk : r k D) (hs : r s D)
    (hX : ∀ i,r (X i) D) (hF : r F D) (law : ProjectionLaw h D H k s X F) :
    ProjectionLaw h (h.value j D) (h.value j H) (h.value j k) (h.value j s) (h.value j ∘ X) (h.value j F) := by
  let μ : ℕ → Fin 8 := fun i => (if hi : i < 8 then ⟨i,hi⟩ else 0)
  let f : Fin 8 → M := ![H,k,s,X 0,X 1,X 2,X 3,F]
  have eq0 : f ∘ μ = env H k s X F := by funext i; rcases i with _|_|_|_|_|_|_|_|n <;> rfl
  have eq1 : h.value j ∘ f ∘ μ = env (h.value j H) (h.value j k) (h.value j s) (h.value j ∘ X) (h.value j F) := by
    funext i; rcases i with _|_|_|_|_|_|_|_|n <;> rfl
  have hf (i : Fin 8) : r (f i) D := by fin_cases i <;> first | exact hH | exact hk | exact hs | exact hF | exact hX 0 | exact hX 1 | exact hX 2 | exact hX 3
  have mem {x} (hx : r x D) := (J.mem (J.source _ dV _ hx) dV).1 hx
  have law' := J.transfer_inside dV L projectionF μ f hf
  rw [eq1,eq0] at law'
  exact (projection_iff (J.closedDomain dV L) (mem hH) (mem hk) (mem hs) (fun i => mem (hX i)) (mem hF)).1 (law'.1 ((projection_iff L hH hk hs hX hF).2 law))

end
end Cotorsion.GBC.Wilson
