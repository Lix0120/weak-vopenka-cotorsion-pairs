import WvpCpc.GBC.OrthogonalClasses
import WvpCpc.GBC.UniqueLifts
import WvpCpc.GBC.WilsonCardinal

namespace Cotorsion.GBC.InternalModule
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M}

/-- The cardinal bound on a precover in the proofs of Theorems 2.1 and 3.1. -/
theorem no_precover_of_cardinal (ring : RingAxioms h R) {N : Fields M} (hN : RightModule h R N)
    (U E K : M → Fields M) (cK : h.ClassMap (fun i => code h (K i)))
    (modU : ∀ i, OrdinalIn r i → RightModule h R (U i))
    (modE : ∀ i, OrdinalIn r i → RightModule h R (E i))
    (modK : ∀ i, OrdinalIn r i → RightModule h R (K i))
    (maps : ∀ i, OrdinalIn r i → ∃ j p t, ExactSequence h (R 0) (K i) (E i) N j p ∧
      Linear h (R 0) (U i) (E i) t ∧ Injection h (U i 0) (E i 0) t)
    (orth : ∀ i, OrdinalIn r i → ∀ j, OrdinalIn r j → Orthogonal h (fun _ => ∅) R (U i) (K j))
    (zero : ∀ i, OrdinalIn r i → ∀ f, Linear h (R 0) (U i) (K i) f →
      ∀ x, r x (U i 0) → h.value f x = K i 1)
    (large : ∀ B, ∃ i, OrdinalIn r i ∧ ∀ f, ¬ Injection h (U i 0) B f) :
    ∃ C : Fin 2 → Set M, (∀ k, C k ∈ classes) ∧ IsPair h C R ∧ ¬ ∃ (P : Fields M) (p : M), IsPrecover h C R P N p := by
  let D := {z | ∃ i, OrdinalIn r i ∧ z = code h (K i)}
  have cD : D ∈ classes := by
    let φ : Elementary 1 1 := .ex ((Elementary.ordinal 0).conj (.relation 0 0 1))
    have cl := h.comprehension φ (fun _ => h.classGraph (fun i => code h (K i))) (fun _ => cK) Fin.elim0
    simpa [φ,Elementary.classOf,h.rel_classGraph,D] using cl
  obtain ⟨C,cC,pair,left,_⟩ := cogenerated_pair h R cD
  refine ⟨C,cC,pair,?_⟩
  rintro ⟨P,p,pMod,pA,pLin,liftP⟩
  obtain ⟨i,oi,big⟩ := large (P 0)
  have uc := (isModule_iff_rightModule h C R _).2 (modU i oi)
  have ua : code h (U i) ∈ C 0 := by
    apply (left _ uc).2
    intro Y _ ⟨j,oj,eq⟩
    obtain rfl := code_injective h eq
    exact (orthogonal_iff_of_classes h R _ _ _ _).1 (orth i oi j oj)
  obtain ⟨j,π,t,seq,ht,it⟩ := maps i oi
  obtain ⟨a,ha,ae⟩ := liftP _ uc ua _ (ht.compose h (modU i oi) seq.right)
  have pk := (left P pMod).1 pA _ ((isModule_iff_rightModule h C R _).2 (modK i oi)) ⟨i,oi,rfl⟩
  obtain ⟨b,hb,be⟩ := lift_of_orthogonal h C ring (modK i oi) (modE i oi) hN
    ((isModule_iff_rightModule h C R _).1 pMod) pk seq pLin
  have eq := seq.equal_lifts (modU i oi) (modK i oi) (modE i oi) hN (ha.compose h (modU i oi) hb) ht (fun x hx => by
    rw [h.compose_value ha.func hx,be _ (h.value_mem ha.func hx),ae x hx,h.compose_value ht.func hx]) (zero i oi)
  apply big a
  refine ⟨ha.func,fun x hx y hy e => it.inj x hx y hy ?_⟩
  simpa only [h.compose_value ha.func hx,h.compose_value ha.func hy] using
    (eq x hx).symm.trans ((h.compose_value ha.func hx).trans ((congrArg (h.value b) e).trans ((h.compose_value ha.func hy).symm.trans (eq y hy))))

end Cotorsion.GBC.InternalModule
