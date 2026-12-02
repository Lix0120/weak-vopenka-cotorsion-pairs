import WvpCpc.Tower.Members
import WvpCpc.Wilson.Jonsson

namespace Cotorsion.InverseSystem.Material
open Wilson Function Set
universe u
noncomputable section

private def codeSeq (X : ZFSet.{u}) (s : ℕ → Members X) := seq (memberVal X ∘ s)
private def seqSet (X : ZFSet.{u}) := ZFSet.range (codeSeq X)
private def codeOp (X : ZFSet.{u}) (F : (ℕ → Members X) → Members X) := graph (codeSeq X) (memberVal X ∘ F)

private theorem codeSeq_inj (X : ZFSet.{u}) : Injective (codeSeq X) := by
  intro s t he
  funext n
  apply (memberVal X).injective
  exact (app_seq _ n).symm.trans ((congrArg (fun z => app z (natSet n)) he).trans (app_seq _ n))

private theorem app_codeOp (X : ZFSet.{u}) (F : (ℕ → Members X) → Members X) (s : ℕ → Members X) :
    app (codeOp X F) (codeSeq X s) = memberVal X (F s) :=
  app_graph (a := codeSeq X) (b := memberVal X ∘ F) (codeSeq_inj X) s

private def IsMap (X t : ZFSet.{u}) := (∀ a ∈ X, app t a ∈ X) ∧
  ∀ a ∈ X, ∀ b ∈ X, app t a = app t b → a = b

private def Realizes (X Y ω S F : ZFSet.{u}) := ∀ g ∈ Y, IsMap X g → ∀ z ∈ X,
  ∃ t ∈ S, ∃ v ∈ S, (∀ n ∈ ω, app v n = app g (app t n)) ∧ app F v = z

private def mapLaw : Law (Fin 12) := .and
  (.all 6 (.var 0) (.mem (.app (.var 5) (.var 6)) (.var 0)))
  (.all 6 (.var 0) (.all 7 (.var 0) (.imp
    (.eq (.app (.var 5) (.var 6)) (.app (.var 5) (.var 7))) (.eq (.var 6) (.var 7)))))

private def realizesLaw : Law (Fin 12) := .all 5 (.var 1) (.imp mapLaw
  (.all 6 (.var 0) (.ex 7 (.var 3) (.ex 8 (.var 3) (.and
    (.all 9 (.var 2) (.eq (.app (.var 8) (.var 9)) (.app (.var 5) (.app (.var 7) (.var 9)))))
    (.eq (.app (.var 4) (.var 8)) (.var 6)))))))

private theorem ground_realizes (X : ZFSet.{u}) (F : (ℕ → Members X) → Members X)
    (hF : ∀ (g : Members X ↪ Members X) (z), ∃ s : ℕ → Members X, F (g ∘ s) = z) :
    Realizes X X.powerset.powerset.powerset omegaSet (seqSet X) (codeOp X F) := by
  intro g _ hg z hz
  obtain ⟨a,rfl⟩ := exists_memberVal hz
  choose f hf using fun x : Members X => exists_memberVal (hg.1 _ (memberVal_mem X x))
  have fi : Injective f := fun x y eq => (memberVal X).injective (hg.2 _ (memberVal_mem X x) _ (memberVal_mem X y)
    ((hf x).symm.trans ((congrArg (memberVal X) eq).trans (hf y))))
  let e : Members X ↪ Members X := ⟨f,fi⟩
  obtain ⟨s,hs⟩ := hF e a
  refine ⟨codeSeq X s,ZFSet.mem_range.mpr ⟨s,rfl⟩,codeSeq X (e ∘ s),ZFSet.mem_range.mpr ⟨_,rfl⟩,?_,?_⟩
  · rintro _ hn
    obtain ⟨n,rfl⟩ := mem_omegaSet.mp hn
    simpa only [codeSeq,app_seq,Function.comp_apply] using hf (s n)
  · rw [app_codeOp,hs]

private theorem pair_mem_pow_pow {X a b : ZFSet.{u}} (ha : a ∈ X) (hb : b ∈ X) :
    ZFSet.pair a b ∈ X.powerset.powerset := by
  apply ZFSet.mem_powerset.mpr
  intro z hz
  rcases ZFSet.mem_pair.mp hz with rfl | rfl
  · exact ZFSet.mem_powerset.mpr fun q hq => ZFSet.mem_singleton.mp hq ▸ ha
  · apply ZFSet.mem_powerset.mpr
    intro q hq
    rcases ZFSet.mem_pair.mp hq with rfl | rfl <;> assumption

variable {C : Set ZFSet.{u}} {κ β : Ordinal.{u}} (w : StrongWitness C κ β)

private theorem image_realizes (X : ZFSet.{u}) (F : (ℕ → Members X) → Members X)
    (hs : J w X = X) (hp : J w X.powerset.powerset.powerset = X.powerset.powerset.powerset)
    (hF : ∀ (g : Members X ↪ Members X) (z), ∃ s : ℕ → Members X, F (g ∘ s) = z) :
    Realizes X X.powerset.powerset.powerset omegaSet (J w (seqSet X)) (J w (codeOp X F)) := by
  let v : Fin 12 → ZFSet.{u} := ![X,X.powerset.powerset.powerset,omegaSet,seqSet X,codeOp X F,∅,∅,∅,∅,∅,∅,∅]
  have hh := (Law.transfer w realizesLaw v).mpr (ground_realizes X F hF)
  change Realizes (J w X) (J w X.powerset.powerset.powerset) (J w omegaSet) (J w (seqSet X)) (J w (codeOp X F)) at hh
  simpa only [hs,hp,J_omega] using hh

private theorem image_seq_values (X : ZFSet.{u}) (hs : J w X = X) {t : ZFSet.{u}} (ht : t ∈ J w (seqSet X))
    (n : ℕ) : app t (natSet n) ∈ X := by
  let p : Law (Fin 5) := .all 0 (.var 2) (.all 1 (.var 3) (.mem (.app (.var 0) (.var 1)) (.var 4)))
  have H := (Law.transfer w p ![∅,∅,seqSet X,omegaSet,X]).mpr (by
    intro a ha b hb
    obtain ⟨f,rfl⟩ := ZFSet.mem_range.mp ha
    obtain ⟨n,rfl⟩ := mem_omegaSet.mp hb
    change app (seq (memberVal X ∘ f)) (natSet n) ∈ X
    rw [app_seq]
    exact memberVal_mem X (f n))
  change ∀ a ∈ J w (seqSet X), ∀ b ∈ J w omegaSet, app a b ∈ J w X at H
  rw [hs,J_omega] at H
  exact H _ ht _ (mem_omegaSet.mpr ⟨n,rfl⟩)

private theorem image_seq_ext (X : ZFSet.{u}) {t v : ZFSet.{u}} (ht : t ∈ J w (seqSet X)) (hv : v ∈ J w (seqSet X))
    (eq : ∀ n : ℕ, app t (natSet n) = app v (natSet n)) : t = v := by
  let p : Law (Fin 6) := .all 0 (.var 3) (.all 1 (.var 3) (.imp
    (.all 2 (.var 4) (.eq (.app (.var 0) (.var 2)) (.app (.var 1) (.var 2)))) (.eq (.var 0) (.var 1))))
  have H := (Law.transfer w p ![∅,∅,∅,seqSet X,omegaSet,∅]).mpr (by
    intro a ha b hb hh
    obtain ⟨f,rfl⟩ := ZFSet.mem_range.mp ha
    obtain ⟨g,rfl⟩ := ZFSet.mem_range.mp hb
    apply congrArg (codeSeq X)
    exact funext fun n => (memberVal X).injective ((app_seq _ n).symm.trans
      ((hh _ (mem_omegaSet.mpr ⟨n,rfl⟩)).trans (app_seq _ n))))
  change ∀ a ∈ J w (seqSet X), ∀ b ∈ J w (seqSet X),
    (∀ d ∈ J w omegaSet, app a d = app b d) → a = b at H
  rw [J_omega] at H
  exact H _ ht _ hv fun d hd => by obtain ⟨n,rfl⟩ := mem_omegaSet.mp hd; exact eq n

/-- The countable-arity Jónsson operation makes every member of X an image
when X and its third power set are fixed. -/
theorem mem_range_J_of_jonsson (X : ZFSet.{u}) (hx : J w X = X)
    (hpow : J w X.powerset.powerset.powerset = X.powerset.powerset.powerset)
    (F₀ : (ℕ → Members X) → Members X)
    (hF : ∀ (g : Members X ↪ Members X) (z), ∃ s : ℕ → Members X, F₀ (g ∘ s) = z)
    {x : ZFSet.{u}} (hx' : x ∈ X) : ∃ a ∈ X, J w a = x := by
  let g := graph (memberVal X) (J w ∘ memberVal X)
  have ev (a : ZFSet.{u}) (ha : a ∈ X) : app g a = J w a := by
    obtain ⟨z,rfl⟩ := exists_memberVal ha
    exact app_graph (a := memberVal X) (b := J w ∘ memberVal X) (memberVal X).injective z
  have lands {a : ZFSet.{u}} (ha : a ∈ X) : J w a ∈ X := hx ▸ (J_mem w).mpr ha
  have hg : g ∈ X.powerset.powerset.powerset := by
    apply ZFSet.mem_powerset.mpr
    intro z hz
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hz
    exact pair_mem_pow_pow (memberVal_mem X a) (lands (memberVal_mem X a))
  have hmap : IsMap X g := ⟨fun a ha => ev a ha ▸ lands ha,fun a ha b hb e => by
    rw [ev a ha,ev b hb] at e
    exact w.j.injective (Subtype.ext e)⟩
  obtain ⟨t,ht,v,hv,comp,output⟩ := image_realizes w X F₀ hx hpow hF g hg hmap x hx'
  choose s hs using fun n => exists_memberVal (image_seq_values w X hx ht n)
  have htarg : J w (codeSeq X s) ∈ J w (seqSet X) := (J_mem w).mpr (ZFSet.mem_range.mpr ⟨s,rfl⟩)
  have heq : v = J w (codeSeq X s) := by
    apply image_seq_ext w X hv htarg
    intro n
    rw [comp _ (mem_omegaSet.mpr ⟨n,rfl⟩),codeSeq,J_seq,app_seq,Function.comp_apply,Function.comp_apply,hs,ev]
    exact image_seq_values w X hx ht n
  refine ⟨memberVal X (F₀ s),memberVal_mem X _,?_⟩
  rw [heq,← J_app,app_codeOp] at output
  exact output

end
end Cotorsion.InverseSystem.Material
