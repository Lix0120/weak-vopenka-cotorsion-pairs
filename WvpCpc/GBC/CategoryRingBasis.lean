import WvpCpc.GBC.CountableGraphSize

namespace Cotorsion.GBC.BoundedGraph.Basis
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
open Classical

def zero := h.opair (h.natOrdinal 0) h.emptySet
def one := h.opair (h.natOrdinal 1) h.emptySet
def ofArrow (f : M) := h.opair (h.natOrdinal 2) f
theorem ofArrow_class : h.ClassMap (ofArrow h) := (h.classMap_const _).pair h h.classMap_id
@[simp] theorem one_ne_zero : one h ≠ zero h := fun e => Nat.one_ne_zero (h.natOrdinal_injective (h.opair_inj e).1)
@[simp] theorem ofArrow_ne_zero (f : M) : ofArrow h f ≠ zero h := fun e => (by decide : 2≠0) (h.natOrdinal_injective (h.opair_inj e).1)
@[simp] theorem ofArrow_ne_one (f : M) : ofArrow h f ≠ one h := fun e => (by decide : 2≠1) (h.natOrdinal_injective (h.opair_inj e).1)

/-- The additive basis of the category ring consists of the arrows and a unit. -/
def basis (I : M) := h.unionPair (h.upair (one h) (one h)) (h.classImage (ofArrow_class h) (arrows h I))
def monoid (I : M) := h.unionPair (h.upair (zero h) (zero h)) (basis h I)

theorem mem_basis {I z : M} : r z (basis h I) ↔ z=one h ∨ ∃ f, r f (arrows h I) ∧ ofArrow h f=z := by
  simp only [basis,h.mem_unionPair,h.mem_upair,or_self,h.mem_classImage]

theorem mem_monoid {I z : M} : r z (monoid h I) ↔ z=zero h ∨ z=one h ∨ ∃ f, r f (arrows h I) ∧ ofArrow h f=z := by
  simp only [monoid,h.mem_unionPair,h.mem_upair,or_self,mem_basis]

def mul (a b : M) := if a=zero h then zero h else if a=one h then b else if b=zero h then zero h else if b=one h then a
  else if target h (h.second b)=source h (h.second a) then ofArrow h (comp h (h.second b) (h.second a)) else zero h

theorem mul_class : h.ClassMap (fun p => mul h (h.first p) (h.second p)) := by
  let A := h.classMap_first.comp h h.classMap_second
  let B := h.classMap_second.comp h h.classMap_second
  let C := B.comp h (h.classMap_second.comp h h.classMap_first)
  let D := A.comp h h.classMap_first
  have cm : h.ClassMap (fun p => ofArrow h (comp h (h.second (h.second p)) (h.second (h.first p)))) := by
    simpa only [Function.comp_def,h.first_pair,h.second_pair] using (((B.pair h A).comp h (comp_class h)).comp h (ofArrow_class h))
  exact Model.ClassMap.ite h (h.classMap_first.equalizer h (h.classMap_const _)) (h.classMap_const _)
    (Model.ClassMap.ite h (h.classMap_first.equalizer h (h.classMap_const _)) h.classMap_second
    (Model.ClassMap.ite h (h.classMap_second.equalizer h (h.classMap_const _)) (h.classMap_const _)
    (Model.ClassMap.ite h (h.classMap_second.equalizer h (h.classMap_const _)) h.classMap_first
    (Model.ClassMap.ite h (C.equalizer h D)
      cm (h.classMap_const _)))))

@[simp] theorem zero_mul (a : M) : mul h (zero h) a=zero h := by simp [mul]
@[simp] theorem one_mul (a : M) : mul h (one h) a=a := by simp [mul]
@[simp] theorem mul_zero (a : M) : mul h a (zero h)=zero h := by by_cases e : a=zero h <;> by_cases e' : a=one h <;> simp [mul,e,e']
@[simp] theorem mul_one (a : M) : mul h a (one h)=a := by by_cases e : a=zero h <;> by_cases e' : a=one h <;> simp [mul,e,e']

theorem mul_arrows (f g : M) : mul h (ofArrow h g) (ofArrow h f) =
    if target h f=source h g then ofArrow h (comp h f g) else zero h := by
  simp only [mul,ofArrow_ne_zero,ofArrow_ne_one,ite_false]
  simp [ofArrow]

theorem mul_mem {I a b : M} (ha : r a (monoid h I)) (hb : r b (monoid h I)) : r (mul h a b) (monoid h I) := by
  rcases (mem_monoid h).1 ha with rfl|rfl|⟨g,hg,rfl⟩
  · exact (mem_monoid h).2 (Or.inl (zero_mul h b))
  · simpa only [one_mul] using hb
  rcases (mem_monoid h).1 hb with rfl|rfl|⟨f,hf,rfl⟩
  · exact (mem_monoid h).2 (Or.inl (mul_zero h _))
  · simpa only [mul_one] using ha
  rw [mul_arrows]
  split_ifs with e
  · exact (mem_monoid h).2 (Or.inr (Or.inr ⟨_,comp_mem h hf hg e,rfl⟩))
  · exact (mem_monoid h).2 (Or.inl rfl)

private theorem onArrows_assoc {I k g f : M} (hk : r k (arrows h I)) (hg : r g (arrows h I)) (hf : r f (arrows h I)) :
    mul h (mul h (ofArrow h k) (ofArrow h g)) (ofArrow h f)=mul h (ofArrow h k) (mul h (ofArrow h g) (ofArrow h f)) := by
  have src (a b : M) : source h (comp h a b)=source h a := source_tag h _ _ _
  have tgt (a b : M) : target h (comp h a b)=target h b := target_tag h _ _ _
  by_cases gk : target h g=source h k <;> by_cases fg : target h f=source h g <;>
    simp only [mul_arrows,gk,fg,src,tgt,ite_true,ite_false,mul_zero,zero_mul]
  exact congrArg (ofArrow h) (comp_assoc h hf hg hk fg gk).symm

theorem mul_assoc {I a b c : M} (ha : r a (monoid h I)) (hb : r b (monoid h I)) (hc : r c (monoid h I)) :
    mul h (mul h a b) c=mul h a (mul h b c) := by
  rcases (mem_monoid h).1 ha with rfl|rfl|⟨k,hk,rfl⟩ <;> try simp only [zero_mul,one_mul]
  rcases (mem_monoid h).1 hb with rfl|rfl|⟨g,hg,rfl⟩ <;> try simp only [mul_zero,zero_mul,one_mul,mul_one]
  rcases (mem_monoid h).1 hc with rfl|rfl|⟨f,hf,rfl⟩ <;> try simp only [mul_zero,zero_mul,one_mul,mul_one]
  exact onArrows_assoc h hk hg hf

/-- The internal multiplication table, including zero products of noncomposable arrows. -/
theorem multiplication (I : M) : ∃ m, IsFunction r (monoid h I) (h.functions (monoid h I) (monoid h I)) m ∧
    ∀ a, r a (monoid h I) → ∀ b, r b (monoid h I) → h.bin m a b=mul h a b := by
  obtain ⟨m,f,v⟩ := (mul_class h).curry (X:=monoid h I) (Y:=monoid h I) (Z:=monoid h I) (fun a ha b hb => by simpa only [h.first_pair,h.second_pair] using mul_mem h ha hb)
  exact ⟨m,f,fun a ha b hb => by simpa only [h.first_pair,h.second_pair] using v a ha b hb⟩

end
end Cotorsion.GBC.BoundedGraph.Basis
