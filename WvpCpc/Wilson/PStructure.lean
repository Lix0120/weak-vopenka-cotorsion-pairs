import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace Cotorsion.Wilson
universe u v w

/-- Words of finite length, with coordinates indexed by Fin n. -/
abbrev Word (X : Type u) := Σ n : ℕ, Fin n → X

def level (X : Type u) (n : ℕ) : Set (Word X) := {s | s.1 = n}

def pull {X : Type u} {n m : ℕ} (π : Fin m → Fin n) (A : Set (Word X)) : Set (Word X) :=
  {s | ∃ x : Fin n → X, s = ⟨n,x⟩ ∧ (⟨m,x ∘ π⟩ : Word X) ∈ A}

def bounded {X : Type u} (E : X → X → Prop) (n : ℕ) (A : Set (Word X)) : Set (Word X) :=
  {s | ∃ (x : Fin n → X) (y : X), s = ⟨n+1,Fin.snoc x y⟩ ∧
    ∃ z, E z y ∧ (⟨n+1,Fin.snoc x z⟩ : Word X) ∈ A}

def properPrefix {X : Type u} (x y : Word X) : Prop :=
  ∃ h : x.1 < y.1, ∀ i : Fin x.1, x.2 i = y.2 (Fin.castLE h.le i)

/-- The well-foundedness predicate on sets of words. -/
def WF {X : Type u} (A : Set (Word X)) : Prop := WellFounded (fun a b : A => properPrefix b.1 a.1)

def words {X : Type u} (C : Set X) : Set (Word X) := {s | ∀ i, s.2 i ∈ C}

/-- A pointed P-structure in Wilson, Definition 2.7.  The relation E is membership
when X is a transitive set. -/
structure PStructure where
  X : Type u
  E : X → X → Prop
  point : Set X

/-- A homomorphism of pointed P-structures, with the partial operations on their domains. -/
structure Hom (P : PStructure.{u}) (Q : PStructure.{v}) where
  map : Set (Word P.X) → Set (Word Q.X)
  inter : ∀ A B, map (A ∩ B) = map A ∩ map B
  compl : ∀ A, map Aᶜ = (map A)ᶜ
  level : ∀ n, map (Cotorsion.Wilson.level P.X n) = Cotorsion.Wilson.level Q.X n
  wf : ∀ A, WF A → WF (map A)
  pull : ∀ {n m : ℕ} (π : Fin m → Fin n) (A : Set (Word P.X)), A ⊆ Cotorsion.Wilson.level P.X m →
    map (Cotorsion.Wilson.pull π A) = Cotorsion.Wilson.pull π (map A)
  bounded : ∀ n (A : Set (Word P.X)), A ⊆ Cotorsion.Wilson.level P.X (n+1) →
    map (Cotorsion.Wilson.bounded P.E n A) = Cotorsion.Wilson.bounded Q.E n (map A)
  point : map (words P.point) = words Q.point

namespace Hom
variable {P : PStructure.{u}} {Q : PStructure.{v}} {R : PStructure.{w}}

theorem monotone (h : Hom P Q) : Monotone h.map := by
  intro a b hab
  rw [← Set.inter_eq_left.mpr hab,h.inter]
  exact Set.inter_subset_right

@[simp] theorem map_empty (h : Hom P Q) : h.map ∅ = ∅ := by
  have he := h.inter (∅ : Set (Word P.X)) (∅ : Set (Word P.X))ᶜ
  rw [h.compl,Set.inter_compl_self,Set.inter_compl_self] at he
  exact he

@[simp] theorem map_univ (h : Hom P Q) : h.map Set.univ = Set.univ := by
  rw [← Set.compl_empty,h.compl,h.map_empty,Set.compl_empty]

def id (P : PStructure.{u}) : Hom P P where
  map := _root_.id
  inter _ _ := rfl
  compl _ := rfl
  level _ := rfl
  wf _ h := h
  pull _ _ _ := rfl
  bounded _ _ _ := rfl
  point := rfl

def comp (g : Hom Q R) (f : Hom P Q) : Hom P R where
  map := g.map ∘ f.map
  inter a b := by simp only [Function.comp_apply,f.inter,g.inter]
  compl a := by simp only [Function.comp_apply,f.compl,g.compl]
  level n := by simp only [Function.comp_apply,f.level,g.level]
  wf a h := g.wf _ (f.wf _ h)
  pull π a ha := by
    simp only [Function.comp_apply,f.pull π a ha,g.pull π _ (f.level _ ▸ f.monotone ha)]
  bounded n a ha := by
    simp only [Function.comp_apply,f.bounded n a ha,g.bounded n _ (f.level _ ▸ f.monotone ha)]
  point := by simp only [Function.comp_apply,f.point,g.point]

end Hom

/-- The map on words induced by a map on letters. -/
def mapWord {X : Type u} {Y : Type v} (i : X → Y) (s : Word X) : Word Y := ⟨s.1,i ∘ s.2⟩

private theorem mapWord_prefix {X : Type u} {Y : Type v} (i : X → Y) {x y : Word X} :
    properPrefix x y → properPrefix (mapWord i x) (mapWord i y) :=
  fun ⟨h,he⟩ => ⟨h,fun n => congrArg i (he n)⟩

/-- Wilson, Lemma 2.4.  Restriction to a transitive subset preserves the pointed operations. -/
def restrict {P : PStructure.{u}} {Q : PStructure.{v}} (i : Q.X → P.X)
    (rel : ∀ {x y}, Q.E x y → P.E (i x) (i y))
    (transitive : ∀ (y : Q.X) (z : P.X), P.E z (i y) → ∃ x, Q.E x y ∧ i x = z)
    (pt : ∀ x, i x ∈ P.point ↔ x ∈ Q.point) : Hom P Q where
  map A := mapWord i ⁻¹' A
  inter _ _ := rfl
  compl _ := rfl
  level _ := rfl
  wf A h := by
    let j : (mapWord i ⁻¹' A) → A := fun s => ⟨mapWord i s.1,s.2⟩
    exact Subrelation.wf (fun {x y} h => mapWord_prefix i h) (InvImage.wf j h)
  pull {n m} π A _ := by
    ext s
    constructor
    · obtain ⟨k,y⟩ := s
      rintro ⟨x,he,hx⟩
      obtain rfl : k = n := congrArg Sigma.fst he
      have eq : i ∘ y = x := sigma_mk_injective he
      subst x
      exact ⟨y,rfl,hx⟩
    · rintro ⟨x,rfl,hx⟩
      exact ⟨i ∘ x,rfl,hx⟩
  bounded n A _ := by
    ext s
    constructor
    · obtain ⟨k,y⟩ := s
      rintro ⟨x,t,he,z,hz,ha⟩
      obtain rfl : k = n+1 := congrArg Sigma.fst he
      have eq : i ∘ y = Fin.snoc x t := sigma_mk_injective he
      have hpre : i ∘ Fin.init y = x := funext fun k => by simpa [Function.comp_def,Fin.init] using congrFun eq k.castSucc
      have hend : i (y (Fin.last n)) = t := by simpa using congrFun eq (Fin.last n)
      obtain ⟨a,hea,rfl⟩ := transitive (y (Fin.last n)) z (hend ▸ hz)
      refine ⟨Fin.init y,y (Fin.last n),congrArg (Sigma.mk (n+1)) (Fin.snoc_init_self y).symm,a,hea,?_⟩
      change (⟨n+1,i ∘ Fin.snoc (Fin.init y) a⟩ : Word P.X) ∈ A
      rw [Fin.comp_snoc,hpre]
      exact ha
    · rintro ⟨x,y,rfl,z,hz,ha⟩
      refine ⟨i ∘ x,i y,?_,i z,rel hz,?_⟩
      · change (Sigma.mk (β := fun k => Fin k → P.X) (n+1) (i ∘ Fin.snoc x y)) = _
        rw [Fin.comp_snoc]
      · change (⟨n+1,i ∘ Fin.snoc x z⟩ : Word P.X) ∈ A at ha
        rw [Fin.comp_snoc] at ha
        exact ha
  point := Set.ext fun s => forall_congr' fun k => pt (s.2 k)

@[ext] theorem Hom.ext {P : PStructure.{u}} {Q : PStructure.{v}} {f g : Hom P Q}
    (h : f.map = g.map) : f = g := by cases f; cases g; simp_all

instance : CategoryTheory.Category.{u} PStructure.{u} where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f

end Cotorsion.Wilson
