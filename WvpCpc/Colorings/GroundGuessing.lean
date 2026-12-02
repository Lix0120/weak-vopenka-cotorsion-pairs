import WvpCpc.Colorings.TrivialNames
import WvpCpc.Colorings.MaterialClub

namespace Cotorsion.Colorings
open Set Cardinal BooleanNames
universe u
variable {D : Type u}

def Guessing.restrict (N : Guessing D) (U : Set D) (inter : ∀ a ∈ N.sets, a ∩ U ∈ N.sets) : Guessing D where
  points := N.points ∩ U
  sets := {a | a ∈ N.sets ∧ a ⊆ U}
  countable_subset _ ha hc _ hx := ⟨N.countable_subset _ ha.1 hc hx,ha.2 hx⟩
  internal a ha hc := by
    obtain ⟨b,hb,hbc,hab⟩ := N.internal a (ha.trans inter_subset_left) hc
    exact ⟨b ∩ U,⟨inter b hb,inter_subset_right⟩,hbc.mono inter_subset_left,
      fun x hx => ⟨hab hx,(ha hx).2⟩⟩
  guess a ha trace := by
    obtain ⟨h,hh,eq⟩ := N.guess a (ha.trans inter_subset_left) (fun b hb hc => by
      have ht := (trace (b ∩ U) ⟨inter b hb,inter_subset_right⟩ (hc.mono inter_subset_left)).1
      have he : a ∩ (b ∩ U) = a ∩ b := Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(ha h.1).2⟩⟩
      exact he ▸ ht)
    refine ⟨h ∩ U,⟨inter h hh,inter_subset_right⟩,Set.ext fun x => ?_⟩
    change ((x ∈ h ∧ x ∈ U) ∧ x ∈ N.points ∧ x ∈ U) ↔ x ∈ a
    have he : x ∈ h ∩ N.points ↔ x ∈ a := Set.ext_iff.mp eq x
    exact ⟨fun k => he.mp ⟨k.1.1,k.2.1⟩,fun k => ⟨⟨(he.mpr k).1,(ha k).2⟩,ha k⟩⟩

def Guessing.toBoolean {I : Type} (N : Guessing D) (d : D) (hd : d ∈ N.points) (Q : I → Relation Prop D)
    (tv : ∀ i a, a ∈ N.sets → ∀ e ∈ N.points, ∀ x y h, (Q i).holds ⊤ a e x y h →
      ∃ x' ∈ N.points, ∃ y' ∈ N.points, ∃ h' ∈ N.sets, (Q i).holds ⊤ a e x' y' h') :
    GuessingAt Q ⊤ d where
  E := N.points
  M := N.sets
  param _ := hd
  extensional := by
    intro q a a' _ he ha hq
    have eq : q = ⊤ := propext ⟨fun _ => trivial,fun _ => hq⟩
    rw [eq] at he
    exact eqAt_top_iff.mp he ▸ ha hq
  countable_subset := by
    intro q a _ ha hc x hx
    have eq : q = ⊤ := propext ⟨fun _ => trivial,fun _ => hx.1⟩
    rw [eq] at hc
    exact N.countable_subset a (ha hx.1) (countableAt_top_iff.mp hc) hx.2
  internal := by
    intro q a _ hn ha hc
    obtain rfl := top_of_pos hn
    obtain ⟨b,hb,bc,ab⟩ := N.internal a (subsetAt_top_iff.mp ha) (countableAt_top_iff.mp hc)
    exact ⟨⊤,le_rfl,true_ne_bot,b,fun _ => hb,countableAt_top_iff.mpr bc,subsetAt_top_iff.mpr ab⟩
  guess := by
    intro q a _ hn ha tr
    obtain rfl := top_of_pos hn
    obtain ⟨h,hh,eq⟩ := N.guess a (subsetAt_top_iff.mp ha) (fun b hb hc => by
      obtain ⟨s,_,sn,hs⟩ := tr ⊤ le_rfl true_ne_bot b (fun _ => hb) (countableAt_top_iff.mpr hc)
      exact hs (true_of_pos sn))
    exact ⟨⊤,le_rfl,true_ne_bot,h,fun _ => hh,eqAt_top_iff.mpr eq⟩
  elementary := by
    intro i q a e x y h _ hn ha he hh
    obtain rfl := top_of_pos hn
    obtain ⟨x',hx,y',hy,h',hh',hv⟩ := tv i a (ha trivial) e (he trivial) x y h hh
    exact ⟨⊤,le_rfl,true_ne_bot,x',y',h',fun _ => hx,fun _ => hy,fun _ => hh',hv⟩

end Cotorsion.Colorings
