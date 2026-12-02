import WvpCpc.GBC.WilsonTermQuotient
import WvpCpc.GBC.WilsonSkolem

namespace Cotorsion.GBC.Wilson.Term
open FilterOn
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {X Y V F : M}
local notation "I₀" => h.functions Y X
local notation "T₀" => termSet N X Y V
local notation "K₀" => quotient h I₀ F T₀

noncomputable section

def member (s : M) (hs : r s T₀) : Members (quotient h I₀ F T₀) r := ⟨termClass h I₀ F T₀ s,(mem_quotient h).2 ⟨_,hs,rfl⟩⟩

def membership (x y : Members (quotient h I₀ F T₀) r) := r (h.opair x.val y.val) (quotientRelation h I₀ F T₀)

theorem los (u : UltraOn h I₀ F) (ne : ∃ x, r x V) {l : ℕ} (p : Elementary 0 l) (t : Fin l → M) (ht : ∀ i, r (t i) T₀) :
    p.realize (membership (F:=F) (N:=N) (X:=X) (Y:=Y) (V:=V)) Fin.elim0 (fun i => member (t i) (ht i)) ↔
      Large r F (fun a => Formula.Holds r V p (fun i => h.value (t i) a)) := by
  induction p with
  | falsum => exact ⟨False.elim,fun e => (u.exists_large e).choose_spec.2⟩
  | eq i j => exact Subtype.ext_iff.trans (class_eq h u.toFilterOn (ht i) (ht j))
  | mem i j => exact class_mem h u.toFilterOn (ht i) (ht j)
  | pred i _ => exact i.elim0
  | imp p q hp hq =>
    have c := Formula.holds_class (V:=V) p (fun i a => h.value (t i) a) (fun i => (h.classMap_const (t i)).apply h h.classMap_id)
    exact (imp_congr (hp t ht) (hq t ht)).trans (u.large_imp c).symm
  | @all n p ih =>
    let env (s : M) := Fin.cons (α:=fun _ => M) s t
    have ht' {s : M} (hs : r s T₀) : ∀ i, r (env s i) T₀ := fun i => Fin.cases hs ht i
    have IH (s : M) (hs : r s T₀) :
        p.realize (membership (F:=F) (N:=N) (X:=X) (Y:=Y) (V:=V)) Fin.elim0
          (Fin.cons (member s hs) (fun i => member (t i) (ht i))) ↔
        Large r F (fun a => Formula.Holds r V p (Fin.cons (h.value s a) (fun i => h.value (t i) a))) := by
      have e := ih (env s) (ht' hs)
      have ve : (fun i => member (F:=F) (env s i) (ht' hs i)) = Fin.cons (member s hs) (fun i => member (t i) (ht i)) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have ev (a : M) : (fun i => h.value (env s i) a) = Fin.cons (h.value s a) (fun i => h.value (t i) a) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      simpa only [ve,ev] using e
    constructor
    · intro hall
      obtain ⟨g,gv,bad,cg⟩ := skolem h ne p
      obtain ⟨s,st,ev⟩ := Term.apply N t (fun i => (mem_termSet N).1 (ht i)) g
        (cg _ (fun i => (h.classMap_const (t i)).apply h h.classMap_id)) (fun _ _ => gv _)
      have hs := (mem_termSet N).2 st
      have H := (IH s hs).1 (hall (member s hs))
      refine u.large_mono H (fun a ha good y hy => ?_)
      by_contra no
      exact bad _ ⟨y,hy,no⟩ (ev a ha ▸ good)
    · intro H z
      obtain ⟨s,hs,e⟩ := (mem_quotient h).1 z.prop
      have eqn : z = member (F:=F) s hs := Subtype.ext e
      subst z
      apply (IH s hs).2
      exact u.large_mono H (fun a ha P => P _ (h.value_mem ((mem_termSet N).1 hs).1 ha))

/-- The diagonal map from V into the internal term model is elementary. -/
theorem diagonal (u : UltraOn h I₀ F) (ne : ∃ x, r x V) :
    ∃ j, IsFunction r V K₀ j ∧ (∀ x, r x V → h.value j x = termClass h I₀ F T₀ (const (h:=h) I₀ x)) ∧
      ∀ {l : ℕ} (p : Elementary 0 l) (x : Fin l → Members V r),
        p.realize (memberRel V r) Fin.elim0 x ↔ p.realize (membership (F:=F) (N:=N) (X:=X) (Y:=Y) (V:=V)) Fin.elim0
            (fun i => member _ ((mem_termSet N).2 (const_term N (x i).prop))) := by
  have cf := h.classMap_relationClass (h.classMap_const T₀) (h.classMap_const (termEq h I₀ F T₀)) (const_class (h.classMap_const I₀) h.classMap_id)
  obtain ⟨_,j,fj,ev,_⟩ := cf.onSet h V
  refine ⟨j,h.IsFunction_of_values fj (fun x hx => (mem_quotient h).2 ⟨_,(mem_termSet N).2 (const_term N hx),ev x hx⟩),ev,?_⟩
  intro l p x
  rw [los u ne p,← Formula.realized V p x]
  have eqn (a : M) (ha : r a I₀) : (fun i => h.value (const (h:=h) I₀ (x i).val) a) = fun i => (x i).val :=
    funext (fun _ => const_value ha)
  exact ⟨fun good => u.large_of_forall (fun a ha => by rwa [eqn a ha]),fun e => by
    obtain ⟨a,ha,p'⟩ := u.exists_large e
    rwa [eqn a ha] at p'⟩

end
end Cotorsion.GBC.Wilson.Term
