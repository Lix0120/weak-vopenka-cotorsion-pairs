import WvpCpc.GBC.WilsonMovedPoint
import WvpCpc.GBC.WilsonPowerWVP
import WvpCpc.GBC.WilsonUltrapower
import WvpCpc.GBC.WilsonCritical

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem RankData.transitive_container (R : RankData h) {n : ℕ} (v : Fin n → M) :
    ∃ V, TransitiveSet r V ∧ ∀ i, r (v i) V := by
  let F := h.finiteUnion (fun i => h.upair (v i) (v i))
  exact ⟨R.level (R.rank F),R.level_transitive (R.ordinal F),fun i => (R.mem_level (R.ordinal F)).2
    (R.rank_mem ((h.mem_finiteUnion _ _).2 ⟨i,h.mem_upair.2 (Or.inl rfl)⟩))⟩

/-- Under WVP, there is a local elementary embedding with a critical point and with any given set in the transitive source. -/
theorem stage_embedding_of_modelWVP (hw : ModelWVP r classes) (R : RankData h) {C : Set M} (hc : C ∈ classes)
    {f : M → M} (cf : h.ClassMap f) (fo : ∀ i, OrdinalIn r i → OrdinalIn r (f i)) :
    ∃ a b, OrdinalIn r a ∧ OrdinalIn r b ∧ (∀ i, r i a → r (f i) a) ∧ (∀ i, r i b → r (f i) b) ∧
    ∀ z, ∃ V W j κ, LocalEmbedding h V W j ∧ r z V ∧ r (R.level a) V ∧ r (R.level b) V ∧ r (R.cut hc b) V ∧
      OrdinalIn r κ ∧ r κ a ∧ κ ≠ h.emptySet ∧ h.successor (h.unionSet κ) ≠ κ ∧
      (∀ x, r x (R.level κ) → h.value j x = x) ∧ r κ (h.value j κ) ∧
      SubsetOf r (R.level a) (h.value j (R.level b)) ∧
      ∀ y, r y (R.level a) → (r y (h.value j (R.cut hc b)) ↔ y ∈ C) := by
  obtain ⟨N⟩ := naturalNumbers_exist h
  obtain ⟨a,b,f',oa,ob,ca,cb,H,nontrivial⟩ := nontrivial_powerHom_of_modelWVP h hw N R hc cf fo
  refine ⟨a,b,oa,ob,ca,cb,fun z => ?_⟩
  obtain ⟨B,F,rg,_⟩ := R.rank_graph (R.level_transitive oa)
  obtain ⟨V,tr,inc⟩ := R.transitive_container ![z,R.level a,R.level b,R.cut hc b,B,F]
  have za : r z V := inc 0
  have ya : r (R.level a) V := inc 1
  have xb : r (R.level b) V := inc 2
  have cut : r (R.cut hc b) V := inc 3
  have xv := tr _ xb
  have yv := tr _ ya
  obtain ⟨U,u⟩ := H.exists_assignmentFilter
  obtain ⟨W,c,j,J,fc,onto,inj,mem,diag⟩ := Term.ultrapower H u.ultra u.cylinder tr ⟨z,za⟩
  have seeds := Term.collapse_seed u (R.level_transitive ob) (R.level_transitive oa) xv J.target fc onto mem
  have contain : SubsetOf r (R.level a) (h.value j (R.level b)) := by
    rw [diag _ xb]
    exact Term.stage_contains u xv xb seeds mem
  have moved := u.moved_in_stage R oa ob xv yv nontrivial c j diag seeds inj contain
  obtain ⟨κ,ok,ka,ne,lim,fix,mk⟩ := J.critical_point R oa ya (inc 4) (inc 5) rg moved
  refine ⟨V,W,j,κ,J,za,ya,xb,cut,ok,ka,ne,lim,fix,mk,contain,fun y hy => ?_⟩
  rw [diag _ cut,Term.stage_cut u xv cut (R.cut_sub hc b) seeds mem hy,R.mem_cut hc]
  exact ⟨And.right,fun yc => ⟨hy,yc⟩⟩

end
end Cotorsion.GBC.Wilson
