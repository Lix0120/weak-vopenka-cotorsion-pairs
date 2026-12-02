import WvpCpc.Coherent.EndHom
import WvpCpc.Transfer.Orthogonal

namespace Cotorsion.Coherent.FreeSummand
open CategoryTheory
universe u
variable {A G : Type u} [Ring A] [AddCommGroup G] [Module A G]
variable (d : FreeSummand (A := A) G)
local notation "S" => (Module.End A G)ᵐᵒᵖ
noncomputable section

def fixedObj (Z : ModuleCat.{u} S) := ModuleCat.of A (d.fixed Z)

def fixedMap {Z W : ModuleCat.{u} S} (f : Z ⟶ W) : d.fixedObj Z ⟶ d.fixedObj W :=
  ModuleCat.ofHom {
    toFun := fun z => ⟨f z.val, by change MulOpposite.op d.e • f z.val = f z.val; rw [← f.hom.map_smul]; exact congrArg f z.prop⟩
    map_add' := fun x y => Subtype.ext (f.hom.map_add x.val y.val)
    map_smul' := fun a x => Subtype.ext (f.hom.map_smul (MulOpposite.op (d.scalar a)) x.val) }

theorem fixed_zero {U Z W : ModuleCat.{u} S} (j : U ⟶ Z) (q : Z ⟶ W) (w : j ≫ q = 0) :
    d.fixedMap j ≫ d.fixedMap q = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp w) x.val)

theorem fixed_exact {U Z W : ModuleCat.{u} S} (j : U ⟶ Z) (q : Z ⟶ W) (w : j ≫ q = 0)
    (hs : (ShortComplex.mk j q w).ShortExact) :
    (ShortComplex.mk (d.fixedMap j) (d.fixedMap q) (d.fixed_zero j q w)).ShortExact := by
  have hid : d.e * d.e = d.e := by rw [← d.scalar_one,d.scalar_mul_scalar,one_mul]
  have project (x : Z) : MulOpposite.op d.e • x ∈ d.fixed Z := by
    change MulOpposite.op d.e • (MulOpposite.op d.e • x) = _
    rw [← mul_smul,← MulOpposite.op_mul,hid]
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (d.fixed_zero j q w)) a
    · intro x hx
      have hx' : x.val ∈ LinearMap.ker q.hom := congrArg Subtype.val (show d.fixedMap q x = 0 from hx)
      have hj := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hs.exact
      change LinearMap.range j.hom = LinearMap.ker q.hom at hj
      obtain ⟨a,ha⟩ := hj.symm ▸ hx'
      have he : MulOpposite.op d.e • a = a := hs.moduleCat_injective_f (by
        change j (MulOpposite.op d.e • a) = j a
        rw [j.hom.map_smul,ha]
        exact x.prop)
      exact ⟨⟨a,he⟩,Subtype.ext ha⟩
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    exact Subtype.ext (hs.moduleCat_injective_f (congrArg Subtype.val h))
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨a,ha⟩ := hs.moduleCat_surjective_g x.val
    refine ⟨⟨_,project a⟩,Subtype.ext ?_⟩
    change q (MulOpposite.op d.e • a) = x.val
    rw [q.hom.map_smul,ha]
    exact x.prop

def evalIso (X : ModuleCat.{u} A) : d.fixedObj (phiObj G X) ≅ X :=
  LinearEquiv.toModuleIso (d.evaluation (X := X))

variable {Z : ModuleCat.{u} (Module.End A G)ᵐᵒᵖ} {X : ModuleCat.{u} A}

def atVector (z : Z) (v : G) : d.fixed Z :=
  ⟨MulOpposite.op (d.rankOne v) • z,by
    change MulOpposite.op d.e • (MulOpposite.op (d.rankOne v) • z) = _
    rw [← mul_smul,← MulOpposite.op_mul,← d.scalar_one,d.rankOne_mul_scalar,one_smul]⟩

def extendValue (r : d.fixedObj Z ⟶ X) (z : Z) : Phi (A := A) G X where
  toFun v := r (d.atVector z v)
  map_add' v t := by
    rw [← r.hom.map_add]
    apply congrArg r
    apply Subtype.ext
    change MulOpposite.op (d.rankOne (v+t)) • z = _; rw [d.rankOne_add,MulOpposite.op_add,add_smul]; rfl
  map_smul' a v := by
    rw [← r.hom.map_smul]
    apply congrArg r
    apply Subtype.ext
    change MulOpposite.op (d.rankOne (a • v)) • z = MulOpposite.op (d.scalar a) • (MulOpposite.op (d.rankOne v) • z); rw [← d.rankOne_mul_scalar,MulOpposite.op_mul,mul_smul]

def extend (r : d.fixedObj Z ⟶ X) : Z ⟶ phiObj G X :=
  ModuleCat.ofHom {
    toFun := d.extendValue r
    map_add' := fun x y => LinearMap.ext fun v => by
      change r (d.atVector (x+y) v) = r (d.atVector x v) + r (d.atVector y v)
      rw [← r.hom.map_add]
      exact congrArg r (Subtype.ext (smul_add _ x y))
    map_smul' := fun a x => LinearMap.ext fun v => by
      change r (d.atVector (a • x) v) = r (d.atVector x (a.unop v))
      apply congrArg r
      apply Subtype.ext
      change MulOpposite.op (d.rankOne v) • (a • x) = _
      rw [← mul_smul,← MulOpposite.op_unop a,← MulOpposite.op_mul,d.end_mul_rankOne]
      rfl }

theorem extend_fixed (f : Z ⟶ phiObj G X) :
    d.extend (d.fixedMap f ≫ (d.evalIso X).hom) = f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro v
  change hom G X (f (MulOpposite.op (d.rankOne v) • z)) (d.incl 1) = hom G X (f z) v
  rw [f.hom.map_smul, hom_smul]
  change hom G X (f z) (d.proj (d.incl 1) • v) = _
  rw [d.proj_incl,one_smul]

include d in
theorem extOrth {M K : ModuleCat.{u} A} (h : ExtOrth M K) : ExtOrth (phiObj G M) (phiObj G K) := by
  intro Z j q w hs
  let T := ShortComplex.mk (d.fixedMap j) (d.fixedMap q) (d.fixed_zero j q w)
  obtain ⟨r,hr⟩ := h.retract T (d.fixed_exact j q w hs) (d.evalIso M).symm (d.evalIso K).symm
  let t := d.extend (r ≫ (d.evalIso K).hom)
  have rt : j ≫ t = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    let y := d.atVector (Z := phiObj G K) f v
    have he : d.atVector (j f) v = (d.fixedMap j) y :=
      Subtype.ext (j.hom.map_smul _ _).symm
    change (d.evalIso K).hom (r (d.atVector (j f) v)) = hom G K f v
    rw [he]
    have hy := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hr) y
    change r (d.fixedMap j y) = y at hy
    rw [hy]
    change hom G K f (d.proj (d.incl 1) • v) = _
    rw [d.proj_incl,one_smul]
  let t' := ShortComplex.Splitting.ofExactOfRetraction _ hs.exact t rt hs.epi_g
  exact ⟨t'.s,t'.s_g⟩

include d in
theorem hom_zero {M K : ModuleCat.{u} A} (h : ∀ f : M ⟶ K, f = 0) (F : phiObj G M ⟶ phiObj G K) : F = 0 := by
  have hh := h ((d.evalIso M).inv ≫ d.fixedMap F ≫ (d.evalIso K).hom)
  have hz : d.fixedMap F ≫ (d.evalIso K).hom = 0 := by
    simpa using congrArg ((d.evalIso M).hom ≫ ·) hh
  rw [← d.extend_fixed F,hz]
  rfl

include d in
theorem card_le (X : ModuleCat.{u} A) : Cardinal.mk X ≤ Cardinal.mk (phiObj G X) :=
  Cardinal.mk_le_of_injective (Subtype.val_injective.comp (d.evaluation (X := X)).symm.injective)

end
end Cotorsion.Coherent.FreeSummand
