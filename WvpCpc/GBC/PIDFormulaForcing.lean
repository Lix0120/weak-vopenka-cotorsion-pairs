import WvpCpc.GBC.PIDAtomicLaws

namespace Cotorsion.GBC.ForcingOrder
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

/-- A class name assigns a regular forcing predicate to every set name. -/
structure ClassName where
  holds : M → M → Prop
  definable : ∀ {a p : M → M}, h.ClassMap a → h.ClassMap p → {t | holds (a t) (p t)} ∈ classes
  mono : ∀ {a p q}, r p P.carrier → r q P.carrier → P.Le q p → holds a p → holds a q
  regular : ∀ {a p}, r p P.carrier → (∀ q, r q P.carrier → P.Le q p → ∃ t, r t P.carrier ∧ P.Le t q ∧ holds a t) → holds a p
  respects : ∀ {a b p}, r p P.carrier → P.ForcesEq a b p → holds a p → holds b p

variable {k : ℕ} (K : Fin k → P.ClassName)

/-- First-order forcing in the language of membership. -/
def ForClasses : {n : ℕ} → Elementary k n → (Fin n → M) → M → Prop
  | _,.falsum,_,_ => False
  | _,.eq i j,v,p => P.ForcesEq (v i) (v j) p
  | _,.mem i j,v,p => P.ForcesMem (v i) (v j) p
  | _,.pred i j,v,p => (K i).holds (v j) p
  | _,.imp φ ψ,v,p => ∀ q, r q P.carrier → P.Le q p → ForClasses φ v q → ForClasses ψ v q
  | _,.all φ,v,p => ∀ x, ForClasses φ (Fin.cons x v) p

theorem forClasses_class {n : ℕ} (φ : Elementary k n) (v : Fin n → M → M) (cv : ∀ i, h.ClassMap (v i))
    {p : M → M} (cp : h.ClassMap p) : {t | P.ForClasses K φ (fun i => v i t) (p t)} ∈ classes := by
  induction φ generalizing p with
  | falsum => exact h.comprehension (.falsum : Elementary 0 1) Fin.elim0 (fun i => i.elim0) Fin.elim0
  | eq i j => exact P.atomicEquality.definable (cv i) (cv j) cp
  | mem i j => exact P.forcesMem_class (cv i) (cv j) cp
  | pred i j => exact (K i).definable (cv j) cp
  | imp φ ψ ih jh =>
    apply h.all_mem_class (h.classMap_const _)
    apply h.implication_class ((h.classMap_second.pair h (h.classMap_first.comp h cp)).membership h (h.classMap_const P.order))
    exact h.implication_class (ih _ (fun i => h.classMap_first.comp h (cv i)) h.classMap_second)
      (jh _ (fun i => h.classMap_first.comp h (cv i)) h.classMap_second)
  | all φ ih =>
    apply allClass (h:=h)
    let w : Fin (_+1) → M → M := Fin.cons h.second (fun (i : Fin _) t => v i (h.first t))
    have cl := ih w (fun i => Fin.cases h.classMap_second (fun j => h.classMap_first.comp h (cv j)) i) (h.classMap_first.comp h cp)
    convert cl using 1
    ext t
    have e : (fun i => w i t) = Fin.cons (h.second t) (fun i => v i (h.first t)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [Set.mem_setOf_eq,e,Function.comp_apply]

theorem forClasses_mono {n : ℕ} (φ : Elementary k n) (v : Fin n → M) {p q : M}
    (mp : r p P.carrier) (mq : r q P.carrier) (qp : P.Le q p) (f : P.ForClasses K φ v p) : P.ForClasses K φ v q := by
  induction φ generalizing p q with
  | falsum => exact f
  | eq => exact P.forcesEq_mono mp mq qp f
  | mem => exact P.forcesMem_mono mp mq qp f
  | pred i _ => exact (K i).mono mp mq qp f
  | imp => exact fun t mt tq => f t mt (P.trans _ mt _ mq _ mp tq qp)
  | all φ ih => exact fun z => ih _ mp mq qp (f z)

theorem forClasses_of_dense {n : ℕ} (φ : Elementary k n) (v : Fin n → M) {p : M} (mp : r p P.carrier)
    (dense : ∀ q, r q P.carrier → P.Le q p → ∃ t, r t P.carrier ∧ P.Le t q ∧ P.ForClasses K φ v t) : P.ForClasses K φ v p := by
  induction φ generalizing p with
  | falsum => exact (dense p mp (P.refl _ mp)).choose_spec.2.2
  | eq => exact P.forcesEq_of_dense mp dense
  | mem => exact P.forcesMem_of_dense dense
  | pred i _ => exact (K i).regular mp dense
  | imp φ ψ _ ih =>
    intro q mq qp yes
    apply ih v mq
    intro t mt tq
    obtain ⟨s,ms,st,imp⟩ := dense t mt (P.trans _ mt _ mq _ mp tq qp)
    exact ⟨s,ms,st,imp s ms (P.refl _ ms) (P.forClasses_mono K φ _ mq ms (P.trans _ ms _ mt _ mq st tq) yes)⟩
  | all φ ih =>
    intro x
    apply ih (Fin.cons x v) mp
    intro q mq qp
    obtain ⟨t,mt,tq,f⟩ := dense q mq qp
    exact ⟨t,mt,tq,f x⟩

theorem forClasses_negative_extension {n : ℕ} (φ : Elementary k n) (v : Fin n → M) {p : M} (mp : r p P.carrier)
    (no : ¬P.ForClasses K φ v p) : ∃ t, r t P.carrier ∧ P.Le t p ∧ ∀ q, r q P.carrier → P.Le q t → ¬P.ForClasses K φ v q := by
  by_contra! none
  exact no (P.forClasses_of_dense K φ v mp none)

/-- Set forcing with no class parameters. -/
abbrev Forces {n : ℕ} (φ : Elementary 0 n) := P.ForClasses Fin.elim0 φ

theorem forces_class {n : ℕ} (φ : Elementary 0 n) (v : Fin n → M → M) (cv : ∀ i, h.ClassMap (v i))
    {p : M → M} (cp : h.ClassMap p) : {t | P.Forces φ (fun i => v i t) (p t)} ∈ classes :=
  P.forClasses_class Fin.elim0 φ v cv cp

theorem forces_mono {n : ℕ} (φ : Elementary 0 n) (v : Fin n → M) {p q : M}
    (mp : r p P.carrier) (mq : r q P.carrier) (qp : P.Le q p) (f : P.Forces φ v p) : P.Forces φ v q :=
  P.forClasses_mono Fin.elim0 φ v mp mq qp f

theorem forces_of_dense {n : ℕ} (φ : Elementary 0 n) (v : Fin n → M) {p : M} (mp : r p P.carrier)
    (dense : ∀ q, r q P.carrier → P.Le q p → ∃ t, r t P.carrier ∧ P.Le t q ∧ P.Forces φ v t) : P.Forces φ v p :=
  P.forClasses_of_dense Fin.elim0 φ v mp dense

theorem negative_extension {n : ℕ} (φ : Elementary 0 n) (v : Fin n → M) {p : M} (mp : r p P.carrier)
    (no : ¬P.Forces φ v p) : ∃ t, r t P.carrier ∧ P.Le t p ∧ ∀ q, r q P.carrier → P.Le q t → ¬P.Forces φ v q :=
  P.forClasses_negative_extension Fin.elim0 φ v mp no

end
end Cotorsion.GBC.ForcingOrder
