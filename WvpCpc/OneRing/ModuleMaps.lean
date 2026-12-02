import WvpCpc.OneRing.Presheaf

namespace Cotorsion.OneRing
open CategoryTheory CategoryRing Classical Opposite
universe u
variable {C : Type u} [SmallCategory C]

theorem zero_or_one : ∀ c : k, c = 0 ∨ c = 1 := by decide

theorem vector_induction {S : Type*} {P : Vector S → Prop} (v : Vector S) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ s, P (delta s)) : P v := by
  induction v using Finsupp.induction_linear with
  | h0 => exact hz
  | hadd a b ha' hb' => exact ha _ _ ha' hb'
  | hsingle i c => rcases zero_or_one c with rfl|rfl; simpa using hz; exact hs i

theorem ring_induction {P : algebra C → Prop} (v : algebra C) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hs : ∀ a, P (element a)) : P v := by
  refine algebra_induction v hz ha fun a c => ?_
  rcases zero_or_one c with rfl|rfl
  · simpa using hz
  · simpa using hs a

variable {P Q : Cᵒᵖ ⥤ Type u}
variable {X : Type*} [AddCommGroup X] [Module (algebra C)ᵐᵒᵖ X]

/-- A map out of a graph module is determined on the formal basis vectors. -/
theorem realization_ext {f g : Realization P →ₗ[(algebra C)ᵐᵒᵖ] X}
    (h : ∀ a, f (delta a) = g (delta a)) : f = g := by
  apply LinearMap.ext
  intro v
  induction v using vector_induction with
  | hz => simp
  | ha x y hx hy => simp [hx,hy]
  | hs a => exact h a

/-- A basis assignment preserving precomposition extends to a right module map. -/
noncomputable def ofBasis (f : Keys P → X)
    (hf : ∀ (a : Arrow C) (v : Keys P), MulOpposite.op (element (some a)) • f v =
      if h : a.tgt = v.1 then f ⟨a.src,P.map (a.hom ≫ eqToHom h).op v.2⟩ else 0) :
    Realization P →ₗ[(algebra C)ᵐᵒᵖ] X := by
  letI : Module k X := Module.compHom X (algebraMap k (algebra C)ᵐᵒᵖ)
  let L := Finsupp.linearCombination k f
  have hd (a) : L (delta a) = f a := by simp [L,delta]
  refine { L.toAddMonoidHom with map_smul' := ?_ }
  intro r v
  obtain ⟨r,rfl⟩ := MulOpposite.op_surjective r
  change L (MulOpposite.op r • v) = MulOpposite.op r • L v
  induction r using ring_induction with
  | hz => simp
  | ha a b ha hb => simp [add_smul,ha,hb]
  | hs a =>
    cases a with
    | none => simp
    | some a =>
      induction v using vector_induction with
      | hz => simp
      | ha x y hx hy => simp only [smul_add,map_add,hx,hy]
      | hs v =>
        rw [element_smul,pull_delta,hd,hf]
        unfold pullBasis
        split_ifs <;> simp [hd]

@[simp] theorem ofBasis_delta (f : Keys P → X) (hf) (v : Keys P) :
    ofBasis f hf (delta v) = f v := by
  letI : Module k X := Module.compHom X (algebraMap k (algebra C)ᵐᵒᵖ)
  change (Finsupp.linearCombination k f) (Finsupp.single v 1) = _
  simp

noncomputable def realizeMap (η : P ⟶ Q) : Realization P →ₗ[(algebra C)ᵐᵒᵖ] Realization Q :=
  ofBasis (fun v => delta ⟨v.1,η.app (op v.1) v.2⟩) fun a v => by
    rw [element_smul,pull_delta]
    unfold pullBasis
    split_ifs with h
    · congr 2
      exact (congrFun (η.naturality (a.hom ≫ eqToHom h).op) v.2).symm
    · rfl

@[simp] theorem realizeMap_delta (η : P ⟶ Q) (v : Keys P) :
    realizeMap η (delta v) = delta ⟨v.1,η.app (op v.1) v.2⟩ := ofBasis_delta _ _ _

theorem realizeMap_injective (η : P ⟶ Q) (hη : ∀ c, Function.Injective (η.app c)) :
    Function.Injective (realizeMap η) := by
  let f : Keys P ↪ Keys Q := ⟨fun v => ⟨v.1,η.app _ v.2⟩,by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have h₁ := congrArg Sigma.fst h
    change i = j at h₁
    subst j
    exact congrArg (Sigma.mk i) (hη _ (eq_of_heq (Sigma.mk.inj_iff.mp h).2))⟩
  have he (v) : realizeMap η v = Finsupp.embDomain f v := by
    induction v using vector_induction with
    | hz => simp
    | ha x y hx hy => simp [hx,hy,Finsupp.embDomain_add]
    | hs a => rw [realizeMap_delta]; simp [delta,Finsupp.embDomain_single,f]
  intro x y h
  exact Finsupp.embDomain_injective f (by simpa only [← he] using h)

end Cotorsion.OneRing
