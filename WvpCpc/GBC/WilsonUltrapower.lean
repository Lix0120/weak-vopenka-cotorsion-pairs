import WvpCpc.GBC.WilsonWellFounded

namespace Cotorsion.GBC.Wilson
universe u v
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
namespace Formula

private def extensionality : Elementary 0 0 := .all (.all ((Elementary.all ((Elementary.mem 0 2).iff (.mem 0 1))).imp (.eq 1 0)))

private theorem realize_extensionality {A : Type*} (m : A → A → Prop) (v : Fin 0 → A) :
    extensionality.realize m Fin.elim0 v ↔ ∀ a b, (∀ c, m c a ↔ m c b) → a = b := by
  simp only [extensionality,Elementary.realize,Elementary.realize_iff,Fin.cons_zero,Fin.cons_one,Fin.cons_succ]
  rfl

theorem realize_equiv {A : Type u} {B : Type v} {s : A → A → Prop} {t : B → B → Prop} (e : A ≃ B)
    (rel : ∀ x y, s x y ↔ t (e x) (e y)) {l : ℕ} (p : Elementary 0 l) (a : Fin l → A) :
    p.realize s Fin.elim0 a ↔ p.realize t Fin.elim0 (fun i => e (a i)) := by
  induction p with
  | falsum => rfl
  | eq i j => exact e.injective.eq_iff.symm
  | mem i j => exact rel _ _
  | pred i _ => exact i.elim0
  | imp p q hp hq => exact imp_congr (hp a) (hq a)
  | all p ih =>
    have ev (x : A) : (fun i => e ((Fin.cons (α:=fun _ => A) x a) i)) = Fin.cons (e x) (fun i => e (a i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have each (x : A) := ev x ▸ ih (Fin.cons x a)
    constructor
    · intro H y
      obtain ⟨x,rfl⟩ := e.surjective y
      exact (each x).1 (H x)
    · exact fun H x => (each x).2 (H (e x))

end Formula
namespace Term
variable {N : NaturalNumbers h} {X Y V q C D F : M}
local notation "I₀" => h.functions Y X
local notation "T₀" => termSet N X Y V
local notation "K₀" => quotient h I₀ F T₀
local notation "E₀" => quotientRelation h I₀ F T₀
local notation "cl" => termClass h I₀ F T₀

private theorem extensional (u : UltraOn h I₀ F) (tr : TransitiveSet r V) (ne : ∃ x, r x V) : ExtensionalOn h K₀ E₀ := by
  have ground : ∀ a b : Members V r, (∀ c, memberRel V r c a ↔ memberRel V r c b) → a = b := by
    intro a b m
    apply Subtype.ext
    apply h.extensional
    intro z
    exact ⟨fun za => (m ⟨z,tr _ a.prop _ za⟩).1 za,fun zb => (m ⟨z,tr _ b.prop _ zb⟩).2 zb⟩
  obtain ⟨_,_,_,el⟩ := diagonal (N:=N) u ne
  have g := (Formula.realize_extensionality _ Fin.elim0).2 ground
  have t := (el Formula.extensionality Fin.elim0).1 g
  have ext := (Formula.realize_extensionality _ _).1 t
  intro x hx y hy same
  exact congrArg Subtype.val (ext ⟨x,hx⟩ ⟨y,hy⟩ (fun w => same w.val w.prop))

/-- The collapsed extender ultrapower of a nonempty transitive set in the given GBC model. -/
theorem ultrapower (H : PowerHom h N X Y C D q) (u : UltraOn h I₀ F)
    (project : ∀ n, r n N.set → ∀ b, IsFunction r n Y b → ∀ A, SubsetOf r A (h.functions n X) →
      (r (Word.pull h X Y b A) F ↔ r A (PowerHom.fiber (h:=h) (X:=X) (f:=q) n b)))
    (tr : TransitiveSet r V) (ne : ∃ x, r x V) :
    ∃ W c j, LocalEmbedding h V W j ∧ IsFunction r K₀ W c ∧
      (∀ w, r w W → ∃ s, r s K₀ ∧ h.value c s = w) ∧
      (∀ s, r s K₀ → ∀ t, r t K₀ → h.value c s = h.value c t → s = t) ∧
      (∀ s, r s K₀ → ∀ t, r t K₀ → (r (h.opair s t) E₀ ↔ r (h.value c s) (h.value c t))) ∧
      ∀ x, r x V → h.value j x = h.value c (cl (const (h:=h) I₀ x)) := by
  obtain ⟨W,c,tw,fc,surj,inj,m⟩ := mostowski h K₀ E₀ (wellFounded H u project) (extensional u tr ne)
  obtain ⟨g,fg,ev,el⟩ := diagonal (N:=N) u ne
  let E : Members K₀ r ≃ Members W r := Equiv.ofBijective (fun x => ⟨h.value c x.val,h.value_mem fc x.prop⟩)
    ⟨fun x y e => Subtype.ext (inj _ x.prop _ y.prop (congrArg Subtype.val e)),fun y => by
      obtain ⟨x,hx,e⟩ := surj _ y.prop
      exact ⟨⟨x,hx⟩,Subtype.ext e⟩⟩
  have erel (x y : Members K₀ r) : membership x y ↔ memberRel W r (E x) (E y) := m _ x.prop _ y.prop
  have valj (x : M) (hx : r x V) : h.value (h.compose g c) x = h.value c (cl (const (h:=h) I₀ x)) := by rw [h.compose_value fg hx,ev x hx]
  refine ⟨W,c,h.compose g c,⟨tr,tw,h.compose_function fg fc,?_⟩,fc,surj,inj,m,valj⟩
  intro l p a
  have le := (el p a).trans (Formula.realize_equiv E erel p _)
  refine le.trans (iff_of_eq (congrArg (p.realize (memberRel W r) Fin.elim0) (funext (fun i => Subtype.ext ?_))))
  exact (valj _ (a i).prop).symm

end Term
end Cotorsion.GBC.Wilson
