import WvpCpc.GBC.PIDForcingTheorem

namespace Cotorsion.GBC.ForcingOrder
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

theorem forClasses_congr {k n : ℕ} (K : Fin k → P.ClassName) (φ : Elementary k n) {v w : Fin n → M} {p : M} (mp : r p P.carrier)
    (agree : ∀ i, P.ForcesEq (v i) (w i) p) : P.ForClasses K φ v p → P.ForClasses K φ w p := by
  induction φ generalizing p with
  | falsum => exact id
  | eq i j => exact fun ij => P.forcesEq_trans mp (P.forcesEq_symm mp (agree i)) (P.forcesEq_trans mp ij (agree j))
  | mem i j => exact P.forcesMem_congr mp (agree i) (agree j)
  | pred i j => exact (K i).respects mp (agree j)
  | imp φ ψ ih jh =>
    intro f q mq qp yes
    have eq i := P.forcesEq_mono mp mq qp (agree i)
    exact jh mq eq (f q mq qp (ih mq (fun i => P.forcesEq_symm mq (eq i)) yes))
  | all φ ih =>
    intro f x
    exact ih (v:=Fin.cons x v) (w:=Fin.cons x w) mp (fun i => Fin.cases (P.forcesEq_refl _ _ mp) agree i) (f x)

theorem forces_congr {n : ℕ} (φ : Elementary 0 n) {v w : Fin n → M} {p : M} (mp : r p P.carrier)
    (agree : ∀ i, P.ForcesEq (v i) (w i) p) : P.Forces φ v p → P.Forces φ w p :=
  P.forClasses_congr Fin.elim0 φ mp agree

theorem forces_conj {n : ℕ} (φ ψ : Elementary 0 n) (v : Fin n → M) {p : M} (mp : r p P.carrier) :
    P.Forces (φ.conj ψ) v p ↔ P.Forces φ v p ∧ P.Forces ψ v p := by
  constructor
  · intro f
    by_contra fail
    rcases not_and_or.mp fail with no|no
    · obtain ⟨q,mq,qp,neg⟩ := P.negative_extension φ v mp no
      exact f q mq qp (fun t mt tq yes => (neg t mt tq yes).elim)
    · obtain ⟨q,mq,qp,neg⟩ := P.negative_extension ψ v mp no
      exact f q mq qp (fun t mt tq _ u mu ut => neg u mu (P.trans _ mu _ mt _ mq ut tq))
  · rintro ⟨yes,other⟩ q mq qp neg
    exact neg q mq (P.refl _ mq) (P.forces_mono φ v mp mq qp yes) q mq (P.refl _ mq) (P.forces_mono ψ v mp mq qp other)

theorem forces_iff {n : ℕ} (φ ψ : Elementary 0 n) (v : Fin n → M) {p : M} (mp : r p P.carrier) :
    P.Forces (φ.iff ψ) v p ↔ ∀ q, r q P.carrier → P.Le q p → (P.Forces φ v q ↔ P.Forces ψ v q) := by
  rw [Elementary.iff,P.forces_conj _ _ _ mp]
  exact ⟨fun ⟨a,b⟩ q m qp => ⟨a q m qp,b q m qp⟩,fun f => ⟨fun q m qp => (f q m qp).1,fun q m qp => (f q m qp).2⟩⟩

theorem forces_disj {n : ℕ} (φ ψ : Elementary 0 n) (v : Fin n → M) {p : M} :
    P.Forces (φ.disj ψ) v p ↔ ∀ q, r q P.carrier → P.Le q p →
      ∃ t, r t P.carrier ∧ P.Le t q ∧ (P.Forces φ v t ∨ P.Forces ψ v t) := by
  classical
  constructor
  · intro f q mq qp
    by_cases yes : ∃ t, r t P.carrier ∧ P.Le t q ∧ P.Forces φ v t
    · obtain ⟨t,mt,tq,yes⟩ := yes
      exact ⟨t,mt,tq,Or.inl yes⟩
    · push_neg at yes
      exact ⟨q,mq,P.refl _ mq,Or.inr (f q mq qp yes)⟩
  · intro d q mq qp neg
    apply P.forces_of_dense ψ v mq
    intro t mt tq
    obtain ⟨s,ms,st,e⟩ := d t mt (P.trans _ mt _ mq _ ((h.pair_mem_product.1 (P.typed _ qp)).2) tq qp)
    exact ⟨s,ms,st,e.resolve_left (neg s ms (P.trans _ ms _ mt _ mq st tq))⟩

theorem forces_ex {n : ℕ} (φ : Elementary 0 (n+1)) (v : Fin n → M) {p : M} :
    P.Forces φ.ex v p ↔ ∀ q, r q P.carrier → P.Le q p →
      ∃ t, r t P.carrier ∧ P.Le t q ∧ ∃ x, P.Forces φ (Fin.cons x v) t := by
  constructor
  · intro f q mq qp
    by_contra! absent
    exact f q mq qp (fun x t mt tq => absent t mt tq x)
  · intro f q mq qp no
    obtain ⟨t,mt,tq,x,yes⟩ := f q mq qp
    exact no x t mt tq yes

theorem exists_of_forces {n : ℕ} (φ : Elementary 0 (n+1)) (v : Fin n → M) (x : M) {p : M} (mp : r p P.carrier)
    (yes : P.Forces φ (Fin.cons x v) p) : P.Forces φ.ex v p :=
  (P.forces_ex φ v).2 (fun q mq qp => ⟨q,mq,P.refl _ mq,x,P.forces_mono _ _ mp mq qp yes⟩)

theorem locally_equal_of_mem_check (C : P.CheckNames) {a D p : M} (mp : r p P.carrier)
    (member : P.ForcesMem a (C.name D) p) : ∃ q, r q P.carrier ∧ P.Le q p ∧ ∃ x, r x D ∧ P.ForcesEq a (C.name x) q := by
  obtain ⟨q,mq,qp,b,s,m,_,_,eq⟩ := member p mp (P.refl _ mp)
  obtain ⟨⟨x,mx,rfl⟩,_⟩ := (C.entries _ _ _).1 m
  exact ⟨q,mq,qp,x,mx,eq⟩

/-- Bounded universal quantification over a checked set reduces to its ground elements. -/
theorem all_in_check (C : P.CheckNames) {n : ℕ} {D : M} (φ : Elementary 0 (n+1)) (v : Fin n → M) {p : M} (mp : r p P.carrier) :
    (∀ a q, r q P.carrier → P.Le q p → P.ForcesMem a (C.name D) q → P.Forces φ (Fin.cons a v) q) ↔
    ∀ x, r x D → P.Forces φ (Fin.cons (C.name x) v) p := by
  constructor
  · intro f x mx
    exact f _ p mp (P.refl _ mp) ((P.forcesMem_check C mp).2 mx)
  · intro f a q mq qp member
    apply P.forces_of_dense _ _ mq
    intro t mt tq
    obtain ⟨s,ms,st,x,mx,eq⟩ := P.locally_equal_of_mem_check C mt (P.forcesMem_mono mq mt tq member)
    have sp := P.trans _ ms _ mq _ mp (P.trans _ ms _ mt _ mq st tq) qp
    exact ⟨s,ms,st,P.forces_congr φ (v:=Fin.cons (C.name x) v) (w:=Fin.cons a v) ms
      (fun i => Fin.cases (P.forcesEq_symm ms eq) (fun _ => P.forcesEq_refl _ _ ms) i) (P.forces_mono _ _ mp ms sp (f x mx))⟩

end
end Cotorsion.GBC.ForcingOrder
