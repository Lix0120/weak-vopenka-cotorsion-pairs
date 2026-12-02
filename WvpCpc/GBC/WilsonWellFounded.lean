import WvpCpc.GBC.WilsonSchedule
import WvpCpc.GBC.WilsonTree

namespace Cotorsion.GBC.Wilson.Term
open FilterOn
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {X Y V q C D F : M}
local notation "I₀" => h.functions Y X
local notation "T₀" => termSet N X Y V
local notation "K₀" => quotient h I₀ F T₀
local notation "E₀" => quotientRelation h I₀ F T₀
local notation "cl" => termClass h I₀ F T₀

private theorem wellFounded_empty {I T : M} (u : UltraOn h I F) (single : ∀ a, r a I → ∀ b, r b I → a = b) :
    WellFoundedOn h (quotient h I F T) (quotientRelation h I F T) := by
  intro S sub ne
  obtain ⟨R⟩ := rankData_exists h
  obtain ⟨a,ai⟩ := u.nonempty u.univ
  let A := h.classSection ((h.classMap_relationClass (h.classMap_const T) (h.classMap_const (termEq h I F T)) h.classMap_second).membership h (h.classMap_const S)) S T
  have mA (t : M) : r t A ↔ r t T ∧ r (termClass h I F T t) S := by simp [A,h.mem_classSection,termClass]
  let g := (h.classMap_id.apply h (h.classMap_const a)).comp h R.rank_class
  let B := h.classImage g A
  have mB (z : M) : r z B ↔ ∃ t, r t A ∧ R.rank (h.value t a) = z := h.mem_classImage g A z
  obtain ⟨x,hx⟩ := ne
  obtain ⟨t,tt,rfl⟩ := (mem_quotient h).1 (sub x hx)
  obtain ⟨z,hz,min⟩ := h.foundation B ⟨_,(mB _).2 ⟨t,(mA _).2 ⟨tt,hx⟩,rfl⟩⟩
  obtain ⟨v,vs,rfl⟩ := (mB _).1 hz
  obtain ⟨vt,sv⟩ := (mA _).1 vs
  refine ⟨_,sv,?_⟩
  intro w sw down
  obtain ⟨s,st,rfl⟩ := (mem_quotient h).1 (sub _ sw)
  obtain ⟨b,hb,rel⟩ := u.exists_large ((class_mem h u.toFilterOn st vt).1 down)
  rw [single b hb a ai] at rel
  exact min _ (R.rank_mem rel) ((mB _).2 ⟨s,(mA _).2 ⟨st,sw⟩,rfl⟩)

/-- Wilson's well-foundedness argument for every internal subset of the finite-coordinate ultrapower. -/
theorem wellFounded (H : PowerHom h N X Y C D q) (u : UltraOn h I₀ F)
    (project : ∀ n, r n N.set → ∀ b, IsFunction r n Y b → ∀ A, SubsetOf r A (h.functions n X) →
      (r (Word.pull h X Y b A) F ↔ r A (PowerHom.fiber (h:=h) (X:=X) (f:=q) n b))) :
    WellFoundedOn h K₀ E₀ := by
  classical
  by_cases ny : ∃ y, r y Y
  · obtain ⟨y,hy⟩ := ny
    intro S sub ne
    by_contra! desc
    obtain ⟨f,b,s⟩ := descending_schedule hy sub ne (fun x hx => desc x hx)
    obtain ⟨R⟩ := rankData_exists h
    apply R.no_descending N H u project (fun i hi => (s i hi).2.1) (fun i hi => (s i hi).2.2.2.1) (fun i hi => (s i hi).2.2.1)
    exact fun i hi => (class_mem h u.toFilterOn (s _ (N.succ hi)).1 (s i hi).1).1 (s i hi).2.2.2.2
  · exact wellFounded_empty u (fun a ha b hb => h.function_ext (h.mem_functions.1 ha) (h.mem_functions.1 hb) (fun y hy => (ny ⟨y,hy⟩).elim))

end Cotorsion.GBC.Wilson.Term
