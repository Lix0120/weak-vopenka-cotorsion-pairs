import WvpCpc.GBC.AdicDigits
import WvpCpc.GBC.AdicRing
import WvpCpc.GBC.RealCodeWords

namespace Cotorsion.GBC.InternalPadic
open Wilson InternalInteger
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem realCode : N.RealCode (completion N) := by
  have zi : N.RealCode (carrier N) := N.realCode_power_square.sub N (fun z hz => by
    obtain ⟨v,rfl⟩ := InternalInteger.represents N hz
    exact (h.mem_powerSet _ _).2 (fun t ht => (h.mem_relationClass.1 ht).1))
  have c := (zi.sequences N).sub N (fun f (hf : r f (sequences N)) => h.mem_functions.2 ((mem_sequences N).1 hf).1)
  let map := h.value (h.quotientMap (sequences N) (relation N))
  have cm : h.ClassMap map := (h.classMap_const _).apply h h.classMap_id
  exact c.of_surj N cm (fun z hz => by
    obtain ⟨x,rfl⟩ := represents N hz
    exact ⟨_,x.2,h.quotientMap_value x.2⟩)

/-- In the model, there are injections in both directions between the 2-adic integers and the continuum. -/
theorem cardinal_continuum : (∃ f, Injection h (h.powerSet N.set) (completion N) f) ∧
    ∃ g, Injection h (completion N) (h.powerSet N.set) g := ⟨continuum_le N,(realCode N).injection N⟩

end
end Cotorsion.GBC.InternalPadic
