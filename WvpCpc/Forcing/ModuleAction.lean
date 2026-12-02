import WvpCpc.Forcing.BooleanPair
import WvpCpc.Forcing.DenseSite

namespace Cotorsion.Forcing
open CategoryTheory CategoryTheory.Limits Opposite DenseSite
universe u
noncomputable section
variable {P : Type u} [Preorder P]
abbrev denseTopology (P : Type u) [Preorder P] := GrothendieckTopology.dense (C := P)
variable {R : Sheaf (denseTopology P) RingCat.{u}}
attribute [local instance] Types.instFunLike Types.instConcreteCategory
local instance : (denseTopology P).PreservesSheafification (forget AddCommGrp.{u}) :=
  GrothendieckTopology.instPreservesSheafification _ _

namespace DenseModule
variable (M : SheafOfModules.{u} R)
abbrev underlying : Sheaf (denseTopology P) (Type u) :=
  (sheafCompose (denseTopology P) (forget AddCommGrp)).obj ((SheafOfModules.toSheaf R).obj M)

def part (b : RegularOpen P) {p : P} (x : M.val.obj (op p)) : M.val.obj (op p) :=
  blend (underlying M) b x (0 : M.val.obj (op p))

theorem part_yes (b : RegularOpen P) {p q : P} (h : q ≤ p) (x : M.val.obj (op p)) (hb : q ∈ b.val) :
    M.val.map (homOfLE h).op (part M b x) = M.val.map (homOfLE h).op x :=
  restrict_blend_of_mem (underlying M) b h _ _ hb

theorem part_no (b : RegularOpen P) {p q : P} (h : q ≤ p) (x : M.val.obj (op p)) (hb : q ∈ (bᶜ).val) :
    M.val.map (homOfLE h).op (part M b x) = (0 : M.val.obj (op q)) := by
  change restrict (underlying M) h (blend _ b x _) = _
  rw [restrict_blend_of_mem_compl _ _ _ _ _ hb]
  exact (M.val.map (homOfLE h).op).hom.map_zero

theorem part_eq (b : RegularOpen P) {p : P} (x z : M.val.obj (op p))
    (yes : ∀ q (h : q ≤ p), q ∈ b.val → M.val.map (homOfLE h).op x = M.val.map (homOfLE h).op z)
    (no : ∀ q (h : q ≤ p), q ∈ (bᶜ).val → (0 : M.val.obj (op q)) = M.val.map (homOfLE h).op z) :
    part M b x = z :=
  deciding_ext (underlying M) b (fun q h hq => (part_yes M b h x hq).trans (yes q h hq))
    (fun q h hq => (part_no M b h x hq).trans (no q h hq))

def partHom (b : RegularOpen P) : M ⟶ M := ⟨{
  app := fun p => ModuleCat.ofHom {
    toFun := fun x => part M b x
    map_add' := fun x y => part_eq M b _ _
      (fun _ h hb => by simp only [map_add,part_yes M b h _ hb])
      (fun _ h hb => by simp only [map_add,part_no M b h _ hb,add_zero])
    map_smul' := fun k x => part_eq M b _ _
      (fun _ h hb => by simp only [M.val.map_smul,part_yes M b h _ hb,RingHom.id_apply])
      (fun _ h hb => by simp only [M.val.map_smul,part_no M b h _ hb,smul_zero,RingHom.id_apply]) }
  naturality := fun {p q} f => by
    ext x
    change part M b (p := q.unop) (M.val.map f x) = M.val.map f (part M b (p := p.unop) x)
    have h := restrict_blend (underlying M) b (leOfHom f.unop) x (0 : M.val.obj p)
    change _ = blend (underlying M) b (p := q.unop) _ (M.val.map f (0 : M.val.obj p)) at h
    rw [(M.val.map f).hom.map_zero] at h
    exact h.symm }⟩

theorem part_natural (b : RegularOpen P) {N : SheafOfModules.{u} R} (f : M ⟶ N) (p : P) (x : M.val.obj (op p)) :
    part N b (f.val.app (op p) x) = f.val.app (op p) (part M b x) := by
  apply part_eq
  · intro q h hb
    rw [← PresheafOfModules.naturality_apply,← PresheafOfModules.naturality_apply,part_yes _ _ _ _ hb]
  · intro q h hb
    rw [← PresheafOfModules.naturality_apply,part_no _ _ _ _ hb,map_zero]

def action (R : Sheaf (denseTopology P) RingCat.{u}) : BooleanAction (RegularOpen P) (SheafOfModules.{u} R) where
  part b := { app := fun M => partHom M b
              naturality := fun {M N} f => by ext p x; exact part_natural M b f p.unop x }
  top M := by
    ext p x
    exact part_eq M ⊤ x x (fun _ _ _ => rfl) (fun q _ hb => ((mem_compl _ _).1 hb q le_rfl (Set.mem_univ q)).elim)
  bot M := by
    ext p x
    exact part_eq M ⊥ x 0 (fun _ _ hb => hb.elim) (fun _ _ _ => (map_zero _).symm)
  inf b c M := by
    ext p x
    apply deciding_ext (underlying M) b
    · intro q h hb
      apply deciding_ext (underlying M) c
      · intro r k hc
        let ha : r ∈ b.val := b.val.lower k hb
        change restrict _ k (restrict _ h _) = restrict _ k (restrict _ h _)
        rw [restrict_restrict,restrict_restrict]
        exact (part_yes M (b ⊓ c) (k.trans h) x ⟨ha,hc⟩).trans
          ((part_yes M c (k.trans h) _ hc).trans (part_yes M b (k.trans h) x ha)).symm
      · intro r k hc
        rw [restrict_restrict,restrict_restrict]
        have hh : r ∈ ((b ⊓ c)ᶜ).val := (mem_compl _ _).2 (fun s hs hm => (mem_compl _ _).1 hc s hs hm.2)
        exact (part_no M _ (k.trans h) x hh).trans (part_no M c (k.trans h) _ hc).symm
    · intro q h hb
      apply deciding_ext (underlying M) c
      · intro r k hc
        rw [restrict_restrict,restrict_restrict]
        have hbc : r ∈ (bᶜ).val := (bᶜ).val.lower k hb
        have hh : r ∈ ((b ⊓ c)ᶜ).val := (mem_compl _ _).2 (fun s hs hm => (mem_compl _ _).1 hbc s hs hm.1)
        exact (part_no M _ (k.trans h) x hh).trans
          ((part_yes M c (k.trans h) _ hc).trans (part_no M b (k.trans h) x hbc)).symm
      · intro r k hc
        rw [restrict_restrict,restrict_restrict]
        have hh : r ∈ ((b ⊓ c)ᶜ).val := (mem_compl _ _).2 (fun s hs hm => (mem_compl _ _).1 hc s hs hm.2)
        exact (part_no M _ (k.trans h) x hh).trans (part_no M c (k.trans h) _ hc).symm

end DenseModule
end
end Cotorsion.Forcing
