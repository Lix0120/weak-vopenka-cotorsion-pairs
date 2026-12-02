import WvpCpc.GBC.IneffableRestriction
import WvpCpc.GBC.NoncanonicalHomName

namespace Cotorsion.GBC.Ineffable.Data
open InverseSystem.Material Wilson RelationalLanguage
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem successor_subset {a b : M} (ob : OrdinalIn r b) (ab : r a b ∨ a=b) : SubsetOf r (h.successor a) (h.successor b) := by
  intro x mx
  rcases ab with lt | rfl
  · apply (h.mem_successor _ _).2
    exact Or.inr (((h.mem_successor _ _).1 mx).elim (fun e => e ▸ lt) (ob.1 a lt x))
  · exact mx

/-- A condition deciding a value different from restriction, at stages above θ. -/
theorem noncanonical (d : Data h) (N : NaturalNumbers h) (gw : GenericWVP N) {θ : M} (ot : OrdinalIn r θ) :
    ∃ a b, OrdinalIn r a ∧ OrdinalIn r b ∧ r θ a ∧ (r a b ∨ a=b) ∧ ∃ P : ForcingOrder h, ∃ f,
      (language h N θ).HomName P (d.stage θ (h.successor b)) (d.stage θ (h.successor a)) f ∧
      ∃ p x y, Decides (h:=h) f p x y ∧ y ≠ down (h:=h) (h.successor a) x := by
  let H (a : M) := d.stage θ (h.successor a)
  let π (z : M) := restriction (h:=h) (h.successor (h.first z)) (h.successor (h.second z))
  have cH : h.ClassMap H := d.stage_class θ h.classMap_successor
  have cπ : h.ClassMap π := restriction_class (h.classMap_first.comp h h.classMap_successor) (h.classMap_second.comp h h.classMap_successor)
  obtain ⟨a,b,oa,ob,ta,ab,P,f,n,p,x,y,dec,ne⟩ := gw.noncanonical_above (language h N θ) ot cH cπ
    (fun _ _ _ => d.stage_structure N θ _) (fun i j oj _ ij => by
      have oi := ij.elim (Model.ordinal_mem oj) (fun e => e ▸ oj)
      simpa only [H,π,h.first_pair,h.second_pair] using
        d.restriction_hom N θ (h.successor_ordinal oi) (h.successor_ordinal oj) (successor_subset oj ij))
    (fun i oi _ x mx => by
      simpa only [π,h.first_pair,h.second_pair] using restriction_self (h.successor_ordinal oi)
        ((d.stage_carrier θ (h.successor i)) ▸ mx))
    (fun i j oj _ ij => by
      simpa only [H,π,h.first_pair,h.second_pair,stage_carrier] using restriction_not_injective (h:=h) oj ij)
  have mx : r x (vertices h (h.successor b)) := (d.stage_carrier θ (h.successor b)) ▸ (n.parts dec).1.2
  exact ⟨a,b,oa,ob,ta,ab,P,f,n,p,x,y,dec,by simpa only [π,h.first_pair,h.second_pair,restriction_value mx] using ne⟩

end
end Cotorsion.GBC.Ineffable.Data
