import WvpCpc.GBC.IntegerDifferences

namespace Cotorsion.GBC.InternalInteger
open Wilson InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

def sumRep (a b : Rep N) : Rep N := (a.1+b.1, a.2+b.2)
def prodRep (a b : Rep N) : Rep N := (a.1*b.1 + a.2*b.2,a.1*b.2 + a.2*b.1)

private theorem sum_respects (a c b d : Rep N) (ab : Same N a b) (cd : Same N c d) : Same N (sumRep N a c) (sumRep N b d) := by
  calc
    (a.1 + c.1) + (b.2 + d.2) = (a.1 + b.2) + (c.1 + d.2) := by ac_rfl
    _ = (b.1 + a.2) + (d.1 + c.2) := congrArg₂ (· + ·) ab cd
    _ = _ := by change _ = (b.1+d.1)+(a.2+c.2); ac_rfl

private theorem prod_first (a b c : Rep N) (ab : Same N a b) : Same N (prodRep N a c) (prodRep N b c) := by
  calc
    (a.1*c.1+a.2*c.2)+(b.1*c.2+b.2*c.1) = (a.1+b.2)*c.1 + (b.1+a.2)*c.2 := by ring
    _ = (b.1+a.2)*c.1 + (a.1+b.2)*c.2 := congrArg₂ (· + ·) (congrArg (· * c.1) ab) (congrArg (· * c.2) ab.symm)
    _ = _ := by change _ = (b.1*c.1+b.2*c.2)+(a.1*c.2+a.2*c.1); ring

private theorem prod_swap (a b : Rep N) : prodRep N a b = prodRep N b a := by
  apply Prod.ext <;> dsimp [prodRep] <;> ring

private theorem prod_respects (a c b d : Rep N) (ab : Same N a b) (cd : Same N c d) : Same N (prodRep N a c) (prodRep N b d) := by
  refine same_trans N (prod_first N a b c ab) ?_
  rw [prod_swap N b c,prod_swap N b d]
  exact prod_first N c d b cd

private theorem sum_exists : ∃ o, IsFunction r (carrier N) (h.functions (carrier N) (carrier N)) o ∧
    ∀ a b, h.bin o (ofPair N a) (ofPair N b) = ofPair N (sumRep N a b) := by
  let a := h.classMap_first.comp h h.classMap_first
  let b := h.classMap_first.comp h h.classMap_second
  let c := h.classMap_second.comp h h.classMap_first
  let d := h.classMap_second.comp h h.classMap_second
  apply operation N ((N.plus_class a c).pair h (N.plus_class b d)) (sumRep N) _ (sum_respects N)
  intro x y
  simp [Function.comp,encode,sumRep]
  rfl

private theorem prod_exists : ∃ o, IsFunction r (carrier N) (h.functions (carrier N) (carrier N)) o ∧
    ∀ a b, h.bin o (ofPair N a) (ofPair N b) = ofPair N (prodRep N a b) := by
  let a := h.classMap_first.comp h h.classMap_first
  let b := h.classMap_first.comp h h.classMap_second
  let c := h.classMap_second.comp h h.classMap_first
  let d := h.classMap_second.comp h h.classMap_second
  apply operation N ((N.plus_class (N.times_class a c) (N.times_class b d)).pair h
    (N.plus_class (N.times_class a d) (N.times_class b c))) (prodRep N) _ (prod_respects N)
  intro x y
  simp [Function.comp,encode,prodRep]
  rfl

def add := (sum_exists N).choose
def mul := (prod_exists N).choose
theorem add_function : IsFunction r (carrier N) (h.functions (carrier N) (carrier N)) (add N) := (sum_exists N).choose_spec.1
theorem mul_function : IsFunction r (carrier N) (h.functions (carrier N) (carrier N)) (mul N) := (prod_exists N).choose_spec.1
@[simp] theorem add_ofPair (a b : Rep N) : h.bin (add N) (ofPair N a) (ofPair N b) = ofPair N (sumRep N a b) := (sum_exists N).choose_spec.2 a b
@[simp] theorem mul_ofPair (a b : Rep N) : h.bin (mul N) (ofPair N a) (ofPair N b) = ofPair N (prodRep N a b) := (prod_exists N).choose_spec.2 a b

def zero := ofPair N (0,0)
def one := ofPair N (1,0)

/-- The internal integer ring, with the usual operations on formal differences. -/
def fields : RingFields M := ![carrier N,zero N,one N,add N,mul N]

theorem axioms : RingAxioms h (fields N) := by
  refine ⟨⟨ofPair_mem N (0,0),add_function N,?_,?_,?_,?_⟩,ofPair_mem N (1,0),mul_function N,?_,?_,?_,?_,?_⟩
  · intro x hx y hy z hz
    obtain ⟨a,rfl⟩ := represents N hx
    obtain ⟨b,rfl⟩ := represents N hy
    obtain ⟨c,rfl⟩ := represents N hz
    change h.bin (add N) (h.bin (add N) _ _) _ = h.bin (add N) _ (h.bin (add N) _ _)
    simp only [add_ofPair]
    apply (ofPair_eq N).2
    dsimp [Same,sumRep]; ring
  · intro x hx
    obtain ⟨a,rfl⟩ := represents N hx
    change h.bin (add N) (ofPair N (0,0)) _ = _
    rw [add_ofPair]; apply (ofPair_eq N).2
    simp [Same,sumRep]
  · intro x hx
    obtain ⟨a,rfl⟩ := represents N hx
    refine ⟨ofPair N (a.2,a.1),ofPair_mem N _,?_⟩
    change h.bin (add N) _ _ = ofPair N (0,0)
    rw [add_ofPair]; apply (ofPair_eq N).2
    dsimp [Same,sumRep]; ring
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := represents N hx
    obtain ⟨b,rfl⟩ := represents N hy
    change h.bin (add N) _ _ = h.bin (add N) _ _
    simp only [add_ofPair]; apply (ofPair_eq N).2
    dsimp [Same,sumRep]; ring
  · intro x hx y hy z hz
    obtain ⟨a,rfl⟩ := represents N hx
    obtain ⟨b,rfl⟩ := represents N hy
    obtain ⟨c,rfl⟩ := represents N hz
    change h.bin (mul N) (h.bin (mul N) _ _) _ = h.bin (mul N) _ (h.bin (mul N) _ _)
    simp only [mul_ofPair]; apply (ofPair_eq N).2
    dsimp [Same,prodRep]; ring
  · intro x hx
    obtain ⟨a,rfl⟩ := represents N hx
    change h.bin (mul N) (ofPair N (1,0)) _ = _
    rw [mul_ofPair]; apply (ofPair_eq N).2
    simp [Same,prodRep]
  · intro x hx
    obtain ⟨a,rfl⟩ := represents N hx
    change h.bin (mul N) _ (ofPair N (1,0)) = _
    rw [mul_ofPair]; apply (ofPair_eq N).2
    simp [Same,prodRep]
  · intro x hx y hy z hz
    obtain ⟨a,rfl⟩ := represents N hx
    obtain ⟨b,rfl⟩ := represents N hy
    obtain ⟨c,rfl⟩ := represents N hz
    change h.bin (mul N) _ (h.bin (add N) _ _) = h.bin (add N) (h.bin (mul N) _ _) (h.bin (mul N) _ _)
    simp only [mul_ofPair,add_ofPair]; apply (ofPair_eq N).2
    dsimp [Same,sumRep,prodRep]; ring
  · intro x hx y hy z hz
    obtain ⟨a,rfl⟩ := represents N hx
    obtain ⟨b,rfl⟩ := represents N hy
    obtain ⟨c,rfl⟩ := represents N hz
    change h.bin (mul N) (h.bin (add N) _ _) _ = h.bin (add N) (h.bin (mul N) _ _) (h.bin (mul N) _ _)
    simp only [mul_ofPair,add_ofPair]; apply (ofPair_eq N).2
    dsimp [Same,sumRep,prodRep]; ring

theorem mul_comm {x y : M} (hx : r x (carrier N)) (hy : r y (carrier N)) : h.bin (mul N) x y = h.bin (mul N) y x := by
  obtain ⟨a,rfl⟩ := represents N hx
  obtain ⟨b,rfl⟩ := represents N hy
  rw [mul_ofPair,mul_ofPair,prod_swap N a b]

/-- The canonical embedding of the model's natural numbers into its integers. -/
def ofNat (a : N.Element) := ofPair N (a,0)
theorem ofNat_injective : Function.Injective (ofNat N) := by
  intro a b eqn
  have eq := (ofPair_eq N).1 eqn
  simpa [Same] using eq

theorem zero_ne_one : fields N 1 ≠ fields N 2 := by
  intro eqn
  have e := ofNat_injective N (a₁:=0) (a₂:=1) eqn
  have se : h.emptySet = h.successor h.emptySet := congrArg Subtype.val e
  exact h.successor_ne_empty _ se.symm

end
end Cotorsion.GBC.InternalInteger
