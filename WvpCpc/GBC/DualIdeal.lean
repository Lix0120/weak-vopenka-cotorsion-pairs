import WvpCpc.GBC.ConeFilter
import WvpCpc.GBC.FineIdealQuotient

namespace Cotorsion.GBC.Wilson.UltraOn
open InternalModule.DirectFamily
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {V U : M} (u : UltraOn h V U)
noncomputable section

def dualIdeal (h : Model r classes) (V U : M) := h.diffSet (h.powerSet V) U

theorem mem_dual {A : M} : r A (dualIdeal h V U) ↔ SubsetOf r A V ∧ ¬r A U := by
  simp only [dualIdeal,h.mem_diffSet,h.mem_powerSet]

include u

theorem compl_not_mem {A : M} (ma : r A U) : ¬r (h.diffSet V A) U := by
  intro m
  obtain ⟨x,mx⟩ := u.nonempty (u.inter _ ma _ m)
  obtain ⟨xA,xn⟩ := h.mem_interSet.1 mx
  exact (h.mem_diffSet.1 xn).2 xA

theorem dual_isIdeal : SetIdeal h V (dualIdeal h V U) where
  typed := fun _ m => (h.mem_powerSet _ _).2 (mem_dual.1 m).1
  empty := mem_dual.2 ⟨fun x m => (h.not_mem_empty x m).elim,u.proper⟩
  lower := by
    intro a b mb sub
    obtain ⟨bv,nb⟩ := mem_dual.1 mb
    exact mem_dual.2 ⟨fun x m => bv _ (sub x m),fun m => nb (u.mono a m b sub bv)⟩
  union := by
    intro a b ma mb
    obtain ⟨av,na⟩ := mem_dual.1 ma
    obtain ⟨bv,nb⟩ := mem_dual.1 mb
    apply mem_dual.2
    refine ⟨fun x m => (h.mem_unionPair.1 m).elim (av x) (bv x),?_⟩
    intro m
    obtain ⟨x,mx⟩ := u.nonempty (u.inter _ m _ (u.inter _ ((u.decide _ av).resolve_left na) _ ((u.decide _ bv).resolve_left nb)))
    obtain ⟨ab,neg⟩ := h.mem_interSet.1 mx
    obtain ⟨nx,ny⟩ := h.mem_interSet.1 neg
    exact (h.mem_unionPair.1 ab).elim (h.mem_diffSet.1 nx).2 (h.mem_diffSet.1 ny).2
  proper := fun m => (mem_dual.1 m).2 u.univ

theorem dual_complete {κ A : M} (comp : FilterComplete h κ U) (sub : SubsetOf r A (dualIdeal h V U)) (size : CardLE h A κ) :
    r (h.unionSet A) (dualIdeal h V U) := by
  let cf := h.classMap_diffSet (h.classMap_const V) h.classMap_id
  have large {a : M} (ma : r a A) : r (h.diffSet V a) U := (u.decide _ (mem_dual.1 (sub a ma)).1).resolve_left (mem_dual.1 (sub a ma)).2
  obtain ⟨b,mb,small⟩ := comp (h.classImage cf A) (fun y m => by
    obtain ⟨a,ma,rfl⟩ := (h.mem_classImage cf _ _).1 m
    exact large ma) ((CardLE.image_le cf).trans size)
  apply mem_dual.2
  constructor
  · intro x mx
    obtain ⟨a,ma,xa⟩ := (h.mem_unionSet _ _).1 mx
    exact (mem_dual.1 (sub a ma)).1 _ xa
  · intro m
    obtain ⟨x,mx⟩ := u.nonempty (u.inter _ m _ mb)
    obtain ⟨mU,xb⟩ := h.mem_interSet.1 mx
    obtain ⟨a,ma,xa⟩ := (h.mem_unionSet _ _).1 mU
    exact (h.mem_diffSet.1 (small _ ((h.mem_classImage cf _ _).2 ⟨a,ma,rfl⟩) x xb)).2 xa

theorem quotient_eq_top {p : M} (mp : r p u.dual_isIdeal.forcing.carrier) :
    p=SetIdeal.classOf h V (dualIdeal h V U) V := by
  obtain ⟨a,eq,nonzero⟩ := u.dual_isIdeal.positive_rep mp
  have aV := (h.mem_powerSet _ _).1 a
  have positive : r (chosenMember h p) U := by by_contra na; exact nonzero (mem_dual.2 ⟨aV,na⟩)
  apply eq.symm.trans
  apply (u.dual_isIdeal.mk_eq a ((h.mem_powerSet _ _).2 (fun _ m => m))).2
  exact ⟨u.dual_isIdeal.leMod_of_subset aV,mem_dual.2 ⟨fun _ m => (h.mem_diffSet.1 m).1,u.compl_not_mem positive⟩⟩

theorem quotient_squareCC {κ e : M} (me : r e κ) : u.dual_isIdeal.forcing.SquareCC κ := by
  intro E sub _
  apply CardLE.of_classMap (h.classMap_const e) (fun _ _ => me)
  intro a ma b mb _
  obtain ⟨x,mx,y,my,rfl⟩ := h.mem_product.1 (sub a ma)
  obtain ⟨z,mz,w,mw,rfl⟩ := h.mem_product.1 (sub b mb)
  exact congrArg₂ h.opair ((u.quotient_eq_top mx).trans (u.quotient_eq_top mz).symm) ((u.quotient_eq_top my).trans (u.quotient_eq_top mw).symm)

end
end Cotorsion.GBC.Wilson.UltraOn
