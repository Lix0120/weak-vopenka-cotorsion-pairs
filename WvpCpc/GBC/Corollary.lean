import WvpCpc.GBC.WilsonProjection
import WvpCpc.GBC.ClassSystemProjection
import WvpCpc.GBC.EnoughInjectives

namespace Cotorsion.GBC
open InternalModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}
noncomputable section

/-- Theorem 1.1, (1) ⇒ (2), in every model of GBC. -/
theorem InternalModule.OrdinalSystem.exists_section_of_modelWVP {h : Model r classes} {R : RingFields M}
    (T : OrdinalSystem h R) (hw : ModelWVP r classes) (ct : T.Continuous) (C : Fin 2 → Set M) :
    ∃ κ, OrdinalIn r κ ∧ HasSection h C R (T.obj (h.successor κ)) (T.obj κ) (T.map κ (h.successor κ)) := by
  have nodes (i : M) (_ : OrdinalIn r i) : T.record i = Diagram.node h (T.obj i) (T.row i) := rfl
  obtain ⟨K,V,W,j,κ,δ,J,ok,ne,lim,jump,fi,od,_,limit,dV,hist,sub,fs,fixed⟩ :=
    TowerHistory.embedding_at_nodes (R 0) T.record_class T.obj T.row nodes hw
  have leg (i : M) (hi : r i κ) : IsFunction r (T.obj κ 0) (T.obj i 0) (h.value (T.row κ) i) :=
    T.row_value hi ▸ (T.linear i κ ok (Or.inl hi)).func
  obtain ⟨lin,mem,add,smul,lower⟩ :=
    TowerHistory.projection_at_successor T.obj T.row T.record T.record_class (R 0) nodes J ok ne lim jump fi
      (K.closedDomain od limit) dV hist sub fs fixed (T.projection_law ok (K.level δ)) leg
  refine ⟨κ,ok,T.section_of_projection C ct ok ne lim _ ((h.classMap_const j).apply h h.classMap_id)
    lin mem add smul ?_⟩
  intro i hi x hx
  simpa only [T.row_value hi,T.row_value ((h.mem_successor _ _).2 (Or.inr hi))] using lower i hi x hx

/-- Corollary 1.2. In every GBC model, WVP implies CPC. -/
theorem satisfiesCPC_of_satisfiesWVP (h : Model r classes) (hw : SatisfiesWVP r classes) :
    SatisfiesCPC r classes := by
  apply (satisfiesCPC_internal_iff h).2
  intro C hc R ring pair
  apply (InternalModule.evaluate_complete_iff h C R).1
  apply InternalModule.complete_of_split_towers ring hc pair
  intro X hX c G T
  exact T.exists_section_of_modelWVP ((satisfiesWVP_iff h).1 hw) hX

end
end Cotorsion.GBC
