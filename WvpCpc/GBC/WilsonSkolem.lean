import WvpCpc.GBC.WilsonTerms
import WvpCpc.GBC.WilsonBounded

namespace Cotorsion.GBC.Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}

namespace Formula
def relativize : {n : ℕ} → Elementary 0 n → Elementary 1 n
  | _,.falsum => .falsum
  | _,.eq i j => .eq i j
  | _,.mem i j => .mem i j
  | _,.pred i _ => i.elim0
  | _,.imp p q => .imp (relativize p) (relativize q)
  | _,.all p => .all ((Elementary.pred 0 0).imp (relativize p))

abbrev Holds (r : M → M → Prop) (V : M) {n : ℕ} (p : Elementary 0 n) (v : Fin n → M) :=
  (relativize p).realize r (fun _ => {x | r x V}) v

theorem holds_all {V : M} {n : ℕ} (p : Elementary 0 (n+1)) (v : Fin n → M) :
    Holds r V (.all p) v ↔ ∀ x, r x V → Holds r V p (Fin.cons x v) := Iff.rfl

theorem realized {n : ℕ} (V : M) (p : Elementary 0 n) (v : Fin n → Members V r) :
    Holds r V p (fun i => (v i).val) ↔ p.realize (memberRel V r) Fin.elim0 v := by
  induction p with
  | falsum => rfl
  | eq i j => exact Subtype.ext_iff.symm
  | mem i j => rfl
  | pred i _ => exact i.elim0
  | imp p q hp hq => exact imp_congr (hp v) (hq v)
  | all p ih =>
    have env (x : Members V r) : (fun i => (Fin.cons (α:=fun _ => Members V r) x v i).val) = Fin.cons x.val (fun i => (v i).val) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have point (x : Members V r) := env x ▸ ih (Fin.cons x v)
    exact ⟨fun H x => (point x).1 (H x.val x.prop),fun H x hx => (point ⟨x,hx⟩).2 (H ⟨x,hx⟩)⟩

theorem holds_class {V : M} {n : ℕ} (p : Elementary 0 n) (a : Fin n → M → M) (ca : ∀ i, h.ClassMap (a i)) :
    {x | Holds r V p (fun i => a i x)} ∈ classes :=
  h.elementary_class (relativize p) (fun _ => h.classMap_id.membership h (h.classMap_const V)) a ca
end Formula

namespace Term
noncomputable section
variable (h)

def pack : {n : ℕ} → (Fin n → M) → M
  | 0,_ => h.emptySet
  | _+1,v => h.opair (v 0) (pack (Fin.tail v))

def unpack : {n : ℕ} → Fin n → M → M
  | 0,i => i.elim0
  | _+1,i => Fin.cases h.first (fun j => (unpack j) ∘ h.second) i

theorem unpack_pack {n : ℕ} (v : Fin n → M) (i : Fin n) : unpack h i (pack h v) = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpack,pack]
    · simpa [unpack,pack] using ih (Fin.tail v) j

theorem unpack_class {n : ℕ} (i : Fin n) : h.ClassMap (unpack h i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih => exact Fin.cases h.classMap_first (fun j => h.classMap_second.comp h (ih j)) i

theorem pack_class {n : ℕ} (a : Fin n → M → M) (ca : ∀ i, h.ClassMap (a i)) : h.ClassMap (fun x => pack h (fun i => a i x)) := by
  induction n with
  | zero => exact h.classMap_const h.emptySet
  | succ n ih => exact (ca 0).pair h (ih (fun i => a i.succ) (fun i => ca i.succ))

/-- A choice function on finite parameter tuples for a counterexample to the formula. -/
theorem skolem {V : M} (ne : ∃ x, r x V) {n : ℕ} (p : Elementary 0 (n+1)) :
    ∃ g : (Fin n → M) → M, (∀ v, r (g v) V) ∧
      (∀ v, (∃ y, r y V ∧ ¬Formula.Holds r V p (Fin.cons y v)) → ¬Formula.Holds r V p (Fin.cons (g v) v)) ∧
      ∀ (a : Fin n → M → M), (∀ i, h.ClassMap (a i)) → h.ClassMap (fun x => g (fun i => a i x)) := by
  classical
  let P := {z | r (h.second z) V ∧ ¬Formula.Holds r V p (Fin.cons (h.second z) (fun i => unpack h i (h.first z)))}
  let a : Fin (n+1) → M → M := Fin.cons h.second (fun i => (unpack h i) ∘ h.first)
  have ca : ∀ i, h.ClassMap (a i) := fun i => Fin.cases h.classMap_second (fun j => h.classMap_first.comp h (unpack_class h j)) i
  have eqn (z : M) : (fun i => a i z) = Fin.cons (h.second z) (fun i => unpack h i (h.first z)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have cp := Formula.holds_class (V:=V) p a ca
  simp only [eqn] at cp
  have cls : P ∈ classes := h.class_conj (h.classMap_second.membership h (h.classMap_const V)) (h.class_neg cp)
  obtain ⟨s,cs,es⟩ := h.choiceMap cls
  obtain ⟨v₀,vV⟩ := ne
  let ok := {z | r (s z) V}
  have cok : ok ∈ classes := cs.membership h (h.classMap_const V)
  let F (z : M) := if _ : z ∈ ok then s z else v₀
  have cf : h.ClassMap F := Model.ClassMap.ite h cok cs (h.classMap_const _)
  have rel (v : Fin n → M) (x : M) : Rel r P (pack h v) x ↔ r x V ∧ ¬ Formula.Holds r V p (Fin.cons x v) := by
    rw [h.rel_iff]
    simp [P,unpack_pack]
  refine ⟨fun v => F (pack h v),fun v => ?_,fun v e => ?_,fun a ca => (pack_class h a ca).comp h cf⟩
  · change r (if _ : pack h v ∈ ok then s (pack h v) else v₀) V
    split_ifs with okv
    · exact okv
    · exact vV
  · obtain ⟨y,vy,bad⟩ := e
    obtain ⟨hsy,bs⟩ := (rel _ _).1 (es (pack h v) ⟨y,(rel _ _).2 ⟨vy,bad⟩⟩)
    show ¬Formula.Holds r V p (Fin.cons (F (pack h v)) v)
    simpa only [F,dif_pos (show pack h v ∈ ok from hsy)] using bs

end
end Term
end Cotorsion.GBC.Wilson
