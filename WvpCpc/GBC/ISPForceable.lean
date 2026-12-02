import WvpCpc.GBC.ISPEvaluationBound
import WvpCpc.GBC.ISPTheorem
import WvpCpc.GBC.PIDForceable

namespace Cotorsion.GBC
open Wilson Set
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace ForcingOrder
open SetFormula
open InverseSystem.Material (Expr)
private abbrev v := Expr.var (A:=ℕ)

def ispWitness : SetFormula 0 := AlgebraFormula.conjunction [
  GraphFormula.ordinal.call [v 0], ISPSyntax.initial.call [v 0], ISPSyntax.regular.call [v 0],
  ISPSyntax.aboveOmegaOne.call [v 1,v 0], ISPSyntax.isp.call [v 1,v 0]]

def ISPAt (N : NaturalNumbers h) (μ : M) := OrdinalIn r μ ∧ (∀ i, r i μ → ¬CardLE h μ i) ∧
  MaterialIneffable.Regular h μ ∧ r N.omegaOne μ ∧ ISP N μ

set_option maxRecDepth 5000 in
theorem ispWitness_iff (N : NaturalNumbers h) (ρ : ℕ → M) (eq : ρ 1=N.set) : ispWitness.interpret h Fin.elim0 ρ ↔ ISPAt N (ρ 0) := by
  simp only [ispWitness,AlgebraFormula.conjunction,interpret,interpret_call,GraphFormula.interpret_ordinal,
    ISPSyntax.initial_iff,ISPSyntax.regular_iff]
  simp (disch := simp [SetTerm.interpret,Function.update,eq]) [ISPSyntax.isp_iff h _ N,SetTerm.interpret,Function.update,ISPAt]
  intro om _ _ _
  exact ISPSyntax.aboveOmegaOne_iff h (fun i => [ρ 1,ρ 0][i]?.getD (ρ 0)) N eq om

def ispWitnessFormula : Elementary 0 2 := ispWitness.compile fun n => .var (if n=0 then 0 else 1)
def existsISPFormula := ispWitnessFormula.ex

theorem realize_ispWitnessFormula (N : NaturalNumbers h) (μ : M) :
    ispWitnessFormula.realize r Fin.elim0 ![μ,N.set] ↔ ISPAt N μ :=
  (SetFormula.realize_compile h _ _ _ _).trans (ispWitness_iff N _ rfl)

theorem realize_existsISPFormula (N : NaturalNumbers h) :
    existsISPFormula.realize r Fin.elim0 ![N.set] ↔ ∃ μ, ISPAt N μ := by
  rw [existsISPFormula,Elementary.realize_ex]
  apply exists_congr
  intro μ
  have e : Fin.cons μ ![N.set]=![μ,N.set] := by funext i; fin_cases i <;> rfl
  rw [e,realize_ispWitnessFormula]

theorem forces_someISP_of_bound (P : ForcingOrder h) (C : P.CheckNames) (N : NaturalNumbers h) {μ κ p : M}
    (mp : r p P.carrier) (cnt : CardLE h (h.domain μ) κ)
    (witness : P.Forces ispWitnessFormula ![μ,C.name N.set] p) :
    P.Forces someISPFormula ![C.name N.set,C.name κ] p := by
  classical
  by_contra no
  obtain ⟨q,mq,qp,neg⟩ := P.negative_extension _ _ mp no
  let A : Set M := {P.carrier,P.order,q,κ,μ,h.domain μ,N.set}
  let B : Set classes := {P.equalityClass,C.checkClass}
  obtain ⟨T,sa,sb,small,_,E,w⟩ := h.exists_countable_elementary A B (by simp [A]) (by simp [B])
  letI : Countable T.sets := small.to_subtype
  have pc : P.carrier ∈ T.sets := sa (by simp [A])
  have po : P.order ∈ T.sets := sa (by simp [A])
  have hn : N.set ∈ T.sets := sa (by simp [A])
  have eqs : P.equalityClass ∈ T.classes := sb (by simp [B])
  have cks : C.checkClass ∈ T.classes := sb (by simp [B])
  let Q := E.restrictOrder w P pc po
  let L := E.naturalNumbers w N hn
  let k : T.sets := ⟨κ,sa (by simp [A])⟩
  let u : T.sets := ⟨μ,sa (by simp [A])⟩
  let D : T.sets := ⟨h.domain μ,sa (by simp [A])⟩
  let s : T.sets := ⟨q,sa (by simp [A])⟩
  let K := E.restrictCheckNames w Q C cks rfl
  have ms : T.mem r s Q.carrier := mq
  have eqκ : (K.name k).1=C.name κ := E.restrictCheckNames_val w Q C cks rfl k
  have eqω : (K.name L.set).1=C.name N.set := E.restrictCheckNames_val w Q C cks rfl L.set
  have e : Subtype.val ∘ ![u,K.name L.set]=![μ,C.name N.set] := by
    funext i
    fin_cases i
    · rfl
    · exact eqω
  have nk : Subtype.val ∘ ![K.name L.set,K.name k]=![C.name N.set,C.name κ] := by
    funext i
    fin_cases i
    · exact eqω
    · exact eqκ
  have fw := E.forces_iff w P Q rfl rfl eqs ispWitnessFormula ![u,K.name L.set] s ms
  rw [e] at fw
  obtain ⟨_,sg,g⟩ := Q.exists_generic_of_countable ms
  obtain ⟨J⟩ := naturalNumbers_exist g.extension_model
  have eqN := g.checked_omega K L J
  have en : (fun i => g.val (![u,K.name L.set] i))=![g.val u,J.set] := by
    funext i
    fin_cases i
    · rfl
    · exact eqN
  have truth := (g.forcing_theorem ispWitnessFormula ![u,K.name L.set]).2 ⟨s,sg,fw.2 (P.forces_mono _ _ mp mq qp witness)⟩
  rw [en,realize_ispWitnessFormula] at truth
  have dom : SubsetOf (T.mem r) (w.domain u) D := by
    intro x mx
    obtain ⟨t,m⟩ := w.mem_domain.1 mx
    have e := w.graphEntry_iff.1 m
    change r (w.opair x t).1 μ at e
    rw [E.opair w h] at e
    exact h.mem_domain.2 ⟨_,h.graphEntry_iff.2 e⟩
  have size := (g.val_cardLE K u).trans (g.checked_cardLE K ((CardLE.of_subset dom).trans ((E.cardinalLE w h D k).2 cnt)))
  have yes : ISPSyntax.SomeISP g.extension_model J (g.checked K k) := ⟨g.val u,truth.1,truth.2.1,truth.2.2.1,
    truth.2.2.2.1,fun i mi => (CardLE.of_subset (truth.1.1 i mi)).trans size,truth.2.2.2.2⟩
  have ev : (fun i => g.val (![K.name L.set,K.name k] i))=![J.set,g.checked K k] := by
    funext i
    fin_cases i
    · exact eqN
    · rfl
  have ft := g.forcing_theorem someISPFormula ![K.name L.set,K.name k]
  rw [ev,realize_someISPFormula g.extension_model] at ft
  obtain ⟨t,tg,tt⟩ := ft.1 yes
  obtain ⟨v,vg,vs,vt⟩ := g.dir sg tg
  have fv := (E.forces_iff w P Q rfl rfl eqs someISPFormula ![K.name L.set,K.name k] v (g.typed vg)).1
    (Q.forces_mono _ _ (g.typed tg) (g.typed vg) vt tt)
  rw [nk] at fv
  apply neg v.1 (g.typed vg) _ fv
  change r (w.opair v s).1 P.order at vs
  rwa [E.opair w h] at vs

end ForcingOrder

/-- If some set forcing forces ISP at some regular μ ≥ ℵ₂, WVP is equivalent to CPC. -/
theorem wvp_iff_cpc_of_forceable_isp (N : NaturalNumbers h) (P : ForcingOrder h) {p : M}
    (mp : r p P.carrier) (isp : P.Forces ForcingOrder.existsISPFormula ![P.checkNames.name N.set] p) :
    SatisfiesWVP r classes ↔ SatisfiesCPC r classes := by
  let C := P.checkNames
  obtain ⟨q,mq,_,u,good⟩ := (P.forces_ex _ _).1 isp p mp (P.refl _ mp)
  have ev : Fin.cons u ![C.name N.set]=![u,C.name N.set] := by funext i; fin_cases i <;> rfl
  rw [ev] at good
  let X := h.unionPair (h.domain u) (h.product P.carrier P.carrier)
  obtain ⟨κ,ok,on,_,initial,_,a,ma,xa⟩ := ModelOps.regular_above N X N.set N.ordinal
  have upper : ∃ b, r b κ ∧ SubsetOf r a b ∧ SubsetOf r N.set b := by
    have oa := Model.ordinal_mem ok ma
    rcases h.ordinal_trichotomy oa N.ordinal with lt|e|gt
    · exact ⟨_,on,N.ordinal.1 _ lt,fun _ m => m⟩
    · exact ⟨_,on,e ▸ fun _ m => m,fun _ m => m⟩
    · exact ⟨_,ma,fun _ m => m,oa.1 _ gt⟩
  obtain ⟨b,mb,ab,nb⟩ := upper
  have bx : SubsetOf r b κ := ok.1 _ mb
  have sprod : CardLE h (h.product P.carrier P.carrier) b :=
    (CardLE.of_subset (Y:=X) (fun _ m => h.mem_unionPair.2 (Or.inr m))).trans (xa.trans (CardLE.of_subset ab))
  have su : CardLE h (h.domain u) κ :=
    (CardLE.of_subset (Y:=X) (fun _ m => h.mem_unionPair.2 (Or.inl m))).trans (xa.trans (CardLE.of_subset (ok.1 _ ma)))
  have cc : P.SquareCC b := fun _ sub _ => (CardLE.of_subset sub).trans sprod
  have cb : P.SquareCC κ := fun a sub ac => (cc a sub ac).trans (CardLE.of_subset bx)
  have big := P.forces_uncountable C N (Model.ordinal_mem ok mb) nb cc (initial b mb) q
  have fs := P.forces_someISP_of_bound C N mq su good
  have inf := ok.1 _ on
  have colors := proposition_B_1_ii_isp N P ok inf cb mq big fs
  obtain ⟨_,_,_,_,equiv,_⟩ := BoundedGraph.exists_skeleton_theorem_2_1 N ok inf
    (fun i mi f inj => initial i mi ⟨f,inj⟩) colors
  exact equiv

end Cotorsion.GBC
