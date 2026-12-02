import WvpCpc.GBC.PIDCheckExtension
import WvpCpc.GBC.PIDCover

namespace Cotorsion.GBC.ForcingOrder.Generic
open Wilson Wilson.DirectedSet InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G) (C : P.CheckNames)
noncomputable section

/-- Every subset of a ground set of size at most |κ| in the extension has a ground cover of size at most κ. -/
theorem ground_cover (N : NaturalNumbers h) {κ D : M} (ok : OrdinalIn r κ)
    (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ) {a : g.Extension}
    (sub : SubsetOf g.member a (g.checked C D)) (cnt : CardLE g.extension_model a (g.checked C κ)) :
    ∃ A, SubsetOf r A D ∧ CardLE h A κ ∧ SubsetOf g.member a (g.checked C A) := by
  let W := g.extension_model
  obtain ⟨f,inj⟩ := cnt
  let F (x : g.Extension) := W.opair (W.value f x) x
  let cF : W.ClassMap F := ((W.classMap_const f).apply W W.classMap_id).pair W W.classMap_id
  let inv := W.classImage cF a
  have entry {i x : g.Extension} : GraphEntry g.member inv i x ↔ g.member x a ∧ W.value f x=i := by
    rw [W.graphEntry_iff,W.mem_classImage]
    constructor
    · rintro ⟨y,my,e⟩
      obtain ⟨e1,rfl⟩ := W.opair_inj e
      exact ⟨my,e1⟩
    · rintro ⟨mx,rfl⟩
      exact ⟨_,mx,rfl⟩
  obtain ⟨v,ev⟩ := Quotient.exists_rep inv
  change g.val v=inv at ev
  have truth : singleValuedFormula.realize g.member Fin.elim0 ![g.val v] := (realize_singleValued g.member (g.val v)).2 (by
    rw [ev]
    intro i x y ix iy
    exact inj.inj x (entry.1 ix).1 y (entry.1 iy).1 ((entry.1 ix).2.trans (entry.1 iy).2.symm))
  have vals : (fun i => g.val (![v] i))=![g.val v] := by funext i; fin_cases i; rfl
  have ft := g.forcing_theorem singleValuedFormula ![v]
  rw [vals] at ft
  obtain ⟨p,pg,hp⟩ := ft.1 truth
  obtain ⟨A,ad,small,contains⟩ := P.ground_cover_of_forced_function C N (D:=D) ok inf cc
    (CardLE.of_subset (X:=κ) (fun _ m => m)) (g.typed pg) hp
  refine ⟨A,ad,small,fun x mx => ?_⟩
  obtain ⟨y,my,rfl⟩ := (g.mem_check C).1 (sub x mx)
  obtain ⟨i,mi,eq⟩ := (g.mem_check C).1 (W.value_mem inj.func mx)
  have ent : GraphEntry g.member (g.val v) (g.checked C i) (g.checked C y) := by rw [ev]; exact entry.2 ⟨mx,eq⟩
  have pair := W.graphEntry_iff.1 ent
  rw [← g.checked_opair C] at pair
  obtain ⟨q,qg,hq⟩ := g.val_mem.1 pair
  obtain ⟨t,tg,tp,tq⟩ := g.dir pg qg
  exact (g.checked_mem C).2 (contains i mi y my t (g.typed tg) tp (P.forcesMem_mono (g.typed qg) (g.typed tg) tq hq))

theorem upper_checked (N : NaturalNumbers h) (L : NaturalNumbers g.extension_model) {κ D : M}
    (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ) (cc : P.SquareCC κ)
    (upper : ∀ A, SubsetOf r A D → CardLE h A κ → ∃ z, r z D ∧ ∀ x, r x A → SubsetOf r x z)
    (big : ¬CardLE g.extension_model (g.checked C κ) L.set) :
    ∀ A, SubsetOf g.member A (g.checked C D) → CardLE g.extension_model A L.omegaOne →
      ∃ z, g.member z (g.checked C D) ∧ ∀ x, g.member x A → SubsetOf g.member x z := by
  intro A sub size
  obtain ⟨B,bd,cnt,ab⟩ := g.ground_cover C N ok inf cc sub (size.trans (L.omegaOne_injection_of_uncountable big))
  obtain ⟨z,mz,le⟩ := upper B bd cnt
  refine ⟨_,(g.checked_mem C).2 mz,fun x mx => ?_⟩
  obtain ⟨y,my,rfl⟩ := (g.mem_check C).1 (ab x mx)
  exact (g.checked_subset C).2 (le y my)

end
end Cotorsion.GBC.ForcingOrder.Generic
