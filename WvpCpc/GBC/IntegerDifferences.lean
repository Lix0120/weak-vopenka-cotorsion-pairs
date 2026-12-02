import WvpCpc.GBC.NaturalSemiring
import WvpCpc.GBC.BinaryQuotient

namespace Cotorsion.GBC.InternalInteger
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

abbrev Rep := N.Element × N.Element
def encode (a : Rep N) : M := h.opair a.1.1 a.2.1
def pairs := h.product N.set N.set

theorem encode_mem (a : Rep N) : r (encode N a) (pairs N) := h.pair_mem_product.2 ⟨a.1.2,a.2.2⟩
theorem represents_pair {x : M} (hx : r x (pairs N)) : ∃ a : Rep N, x = encode N a := by
  obtain ⟨a,ha,b,hb,e⟩ := h.mem_product.1 hx
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩),e⟩

def Same (a b : Rep N) : Prop := a.1 + b.2 = b.1 + a.2

private theorem equivalence_exists : ∃ E, ∀ a b : Rep N, r (h.opair (encode N a) (encode N b)) E ↔ Same N a b := by
  let c₁ := N.plus_class (h.classMap_first.comp h h.classMap_first) (h.classMap_second.comp h h.classMap_second)
  let c₂ := N.plus_class (h.classMap_second.comp h h.classMap_first) (h.classMap_first.comp h h.classMap_second)
  obtain ⟨E,mE⟩ := h.separation _ (c₁.equalizer h c₂) (h.product (pairs N) (pairs N))
  refine ⟨E,fun a b => ?_⟩
  rw [mE,and_iff_right (h.pair_mem_product.2 ⟨encode_mem N a,encode_mem N b⟩)]
  change N.plus (h.first (h.first _)) (h.second (h.second _)) = N.plus (h.first (h.second _)) (h.second (h.first _)) ↔ _
  simp only [encode,h.first_pair,h.second_pair]
  change ((a.1+b.2 : N.Element).1 = (b.1+a.2 : N.Element).1) ↔ a.1+b.2 = b.1+a.2
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

def equivalence := (equivalence_exists N).choose
theorem mem_equivalence (a b : Rep N) : r (h.opair (encode N a) (encode N b)) (equivalence N) ↔ Same N a b :=
  (equivalence_exists N).choose_spec a b

theorem same_trans {a b c : Rep N} (ab : Same N a b) (bc : Same N b c) : Same N a c := by
  apply add_right_cancel (b:=b.2)
  calc
    (a.1 + c.2) + b.2 = (a.1 + b.2) + c.2 := by ac_rfl
    _ = (b.1 + a.2) + c.2 := congrArg (· + c.2) ab
    _ = (b.1 + c.2) + a.2 := by ac_rfl
    _ = (c.1 + b.2) + a.2 := congrArg (· + a.2) bc
    _ = _ := by ac_rfl

theorem setoid : h.SetoidOn (pairs N) (equivalence N) where
  refl x hx := by obtain ⟨a,rfl⟩ := represents_pair N hx; exact (mem_equivalence N a a).2 rfl
  symm x hx y hy xy := by
    obtain ⟨a,rfl⟩ := represents_pair N hx
    obtain ⟨b,rfl⟩ := represents_pair N hy
    exact (mem_equivalence N b a).2 ((mem_equivalence N a b).1 xy).symm
  trans x hx y hy z hz xy yz := by
    obtain ⟨a,rfl⟩ := represents_pair N hx
    obtain ⟨b,rfl⟩ := represents_pair N hy
    obtain ⟨c,rfl⟩ := represents_pair N hz
    exact (mem_equivalence N a c).2 (same_trans N ((mem_equivalence N a b).1 xy) ((mem_equivalence N b c).1 yz))

/-- The set of formal differences of pairs of internal natural numbers. -/
def carrier := h.quotient (pairs N) (equivalence N)
def ofPair (a : Rep N) := h.relationClass (pairs N) (equivalence N) (encode N a)
theorem ofPair_mem (a : Rep N) : r (ofPair N a) (carrier N) := h.mem_quotient.2 ⟨_,encode_mem N a,rfl⟩
theorem represents {z : M} (hz : r z (carrier N)) : ∃ a : Rep N, z = ofPair N a := by
  obtain ⟨v,hv,rfl⟩ := h.mem_quotient.1 hz
  obtain ⟨a,rfl⟩ := represents_pair N hv
  exact ⟨a,rfl⟩
theorem ofPair_eq {a b : Rep N} : ofPair N a = ofPair N b ↔ Same N a b :=
  (h.relationClass_eq (setoid N) (encode_mem N a) (encode_mem N b)).trans (mem_equivalence N a b)

/-- Descent of an internal binary operation on pairs to their formal differences. -/
theorem operation {g : M → M} (cg : h.ClassMap g) (op : Rep N → Rep N → Rep N)
    (raw : ∀ a b, g (h.opair (encode N a) (encode N b)) = encode N (op a b))
    (respects : ∀ a c b d, Same N a b → Same N c d → Same N (op a c) (op b d)) :
    ∃ t, IsFunction r (carrier N) (h.functions (carrier N) (carrier N)) t ∧
      ∀ a b : Rep N, h.bin t (ofPair N a) (ofPair N b) = ofPair N (op a b) := by
  obtain ⟨O,F,e⟩ := cg.curry (X:=pairs N) (Y:=pairs N) (Z:=pairs N) (fun x hx y hy => by
    obtain ⟨a,rfl⟩ := represents_pair N hx
    obtain ⟨b,rfl⟩ := represents_pair N hy
    exact raw a b ▸ encode_mem N (op a b))
  let q := h.quotientMap (pairs N) (equivalence N)
  have fq := h.quotientMap_function (pairs N) (equivalence N)
  have eqv (a : Rep N) : h.value q (encode N a) = ofPair N a := h.quotientMap_value (encode_mem N a)
  have sur (x : M) (hx : r x (carrier N)) : ∃ a, r a (pairs N) ∧ h.value q a = x := by
    obtain ⟨a,rfl⟩ := represents N hx
    exact ⟨_,encode_mem N a,eqv a⟩
  have ev (a b : Rep N) : h.bin O (encode N a) (encode N b) = encode N (op a b) := (e _ (encode_mem N a) _ (encode_mem N b)).trans (raw a b)
  obtain ⟨t,ft,et⟩ := h.binary_desc fq sur fq sur fq F (fun x hx y hy z hz w hw xz yw => by
    obtain ⟨a,rfl⟩ := represents_pair N hx
    obtain ⟨b,rfl⟩ := represents_pair N hy
    obtain ⟨c,rfl⟩ := represents_pair N hz
    obtain ⟨d,rfl⟩ := represents_pair N hw
    change h.value q _ = h.value q _
    rw [ev,ev,eqv,eqv]
    apply (ofPair_eq N).2 (respects a b c d _ _)
    · exact (ofPair_eq N).1 ((eqv a).symm.trans (xz.trans (eqv c)))
    · exact (ofPair_eq N).1 ((eqv b).symm.trans (yw.trans (eqv d))))
  refine ⟨t,ft,fun a b => ?_⟩
  have out := et _ (encode_mem N a) _ (encode_mem N b)
  change h.bin t (h.value q _) (h.value q _) = h.value q _ at out
  rwa [eqv,eqv,ev,eqv] at out

end
end Cotorsion.GBC.InternalInteger
