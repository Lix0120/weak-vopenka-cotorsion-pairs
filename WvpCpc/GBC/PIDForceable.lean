import WvpCpc.GBC.PIDTheorem
import WvpCpc.GBC.OneRingTheorem

namespace Cotorsion.GBC
open Wilson Set
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace ForcingOrder

theorem Generic.checked_uncountable {P : ForcingOrder h} {G : Set M} (g : P.Generic G)
    (C : P.CheckNames) (N : NaturalNumbers h) {μ κ : M} (om : OrdinalIn r μ)
    (inf : SubsetOf r N.set μ) (cc : P.SquareCC μ) (large : ¬CardLE h κ μ) :
    ¬CardLE g.extension_model (g.checked C κ) (g.checked C N.set) := by
  intro cnt
  have bound := cnt.trans (CardLE.of_subset ((g.checked_subset C).2 inf))
  obtain ⟨A,_,small,covers⟩ := g.ground_cover C N om inf cc (fun _ m => m) bound
  exact large ((CardLE.of_subset ((g.checked_subset C).1 covers)).trans small)

/-- If the square is μ⁺-cc, every condition forces the uncountability of any
ground set of cardinality greater than μ. -/
theorem forces_uncountable (P : ForcingOrder h) (C : P.CheckNames) (N : NaturalNumbers h)
    {μ κ : M} (om : OrdinalIn r μ) (inf : SubsetOf r N.set μ) (cc : P.SquareCC μ)
    (large : ¬CardLE h κ μ) (p : M) : P.Forces uncountableFormula ![C.name κ,C.name N.set] p := by
  classical
  intro q mq _ cnt
  let A : Set M := {P.carrier,P.order,q,μ,κ,N.set}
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
  let m : T.sets := ⟨μ,sa (by simp [A])⟩
  let k : T.sets := ⟨κ,sa (by simp [A])⟩
  let t : T.sets := ⟨q,sa (by simp [A])⟩
  let K := E.restrictCheckNames w Q C cks rfl
  have mt : T.mem r t Q.carrier := mq
  have kn : Subtype.val ∘ ![K.name k,K.name L.set] = ![C.name κ,C.name N.set] := by
    funext i
    fin_cases i
    · exact E.restrictCheckNames_val w Q C cks rfl k
    · exact E.restrictCheckNames_val w Q C cks rfl L.set
  have fc := E.forces_iff w P Q rfl rfl eqs cardinalLEFormula ![K.name k,K.name L.set] t mt
  rw [kn] at fc
  obtain ⟨_,tg,g⟩ := Q.exists_generic_of_countable mt
  have yes := (g.forcing_theorem cardinalLEFormula ![K.name k,K.name L.set]).2 ⟨t,tg,fc.2 cnt⟩
  have e : (fun i => g.val (![K.name k,K.name L.set] i))=![g.checked K k,g.checked K L.set] := by
    funext i
    fin_cases i <;> rfl
  rw [e,realize_cardinalLEFormula g.extension_model] at yes
  exact g.checked_uncountable K L ((E.ordinal m).2 om) ((E.subset L.set m).2 inf)
    (E.squareCC w h P pc po m cc) (fun le => large ((E.cardinalLE w h k m).1 le)) yes

private theorem cardinal_bound (P : ForcingOrder h) (N : NaturalNumbers h) :
    ∃ μ, OrdinalIn r μ ∧ SubsetOf r N.set μ ∧ CardLE h (h.product P.carrier P.carrier) μ := by
  obtain ⟨a,_,oa,onto⟩ := ModelOps.enumeration_exists h (h.product P.carrier P.carrier)
  obtain ⟨f,back,_⟩ := onto.section_injection
  have size : CardLE h (h.product P.carrier P.carrier) a := ⟨f,back⟩
  rcases h.ordinal_trichotomy oa N.ordinal with lt | eq | gt
  · exact ⟨N.set,N.ordinal,fun _ m => m,size.trans (CardLE.of_subset (N.ordinal.1 _ lt))⟩
  · exact ⟨N.set,N.ordinal,fun _ m => m,eq ▸ size⟩
  · exact ⟨a,oa,oa.1 _ gt,size⟩

end ForcingOrder

/-- If some set forcing forces PID, WVP is equivalent to CPC (Proposition B.1 and Theorem 2.1). -/
theorem wvp_iff_cpc_of_forceable_pid (N : NaturalNumbers h) (P : ForcingOrder h) {p : M}
    (mp : r p P.carrier) (pid : P.Forces ForcingOrder.pidAllFormula ![P.checkNames.name N.set] p) :
    SatisfiesWVP r classes ↔ SatisfiesCPC r classes := by
  obtain ⟨μ,om,inf,bound⟩ := P.cardinal_bound N
  obtain ⟨κ,ok,big,least⟩ := ModelOps.hartogs_exists h μ
  have mκ : SubsetOf r μ κ := by
    rcases h.ordinal_trichotomy om ok with lt | eq | gt
    · exact ok.1 _ lt
    · subst κ
      exact fun _ m => m
    · exact (big (CardLE.of_subset (om.1 _ gt))).elim
  have initial : ∀ b, r b κ → ∀ f, ¬Injection h κ b f := fun b mb f inj =>
    big ((show CardLE h κ b from ⟨f,inj⟩).trans (least b mb))
  have cc : P.SquareCC μ := fun _ sub _ => (CardLE.of_subset sub).trans bound
  have ccκ : P.SquareCC κ := fun E sub ac => (cc E sub ac).trans (CardLE.of_subset mκ)
  have infκ : SubsetOf r N.set κ := fun x mx => mκ x (inf x mx)
  have colors := proposition_B_1_ii_pid N P ok infκ ccκ mp (P.forces_uncountable P.checkNames N om inf cc big p) pid
  obtain ⟨_,_,_,_,eqn,_⟩ := BoundedGraph.exists_skeleton_theorem_2_1 N ok infκ initial colors
  exact eqn

end Cotorsion.GBC
