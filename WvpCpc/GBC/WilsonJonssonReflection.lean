import WvpCpc.GBC.WilsonPowerHull
import WvpCpc.GBC.WilsonLocalFunctions

namespace Cotorsion.GBC.Wilson.LocalEmbedding
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {U W j : M} (J : LocalEmbedding h U W j)

private def InjLaw (r : M → M → Prop) (X g : M) := ∀ a, r a X → ∀ b, r b X → ∀ z, r z X →
  GraphEntry r g a z → GraphEntry r g b z → a = b
private def ProductLaw (r : M → M → Prop) (ω X s g v : M) := ∀ i, r i ω → ∀ a, r a X → ∀ b, r b X →
  GraphEntry r s i a → GraphEntry r g a b → GraphEntry r v i b
private def JonssonLaw (r : M → M → Prop) (X ω G S F : M) := ∀ g, r g G → InjLaw r X g → ∀ z, r z X →
  ∃ s, r s S ∧ ∃ v, r v S ∧ ProductLaw r ω X s g v ∧ GraphEntry r F v z

private def law : BoundedFormula :=
  let inj := BoundedFormula.allIn 10 0 (.allIn 11 0 (.allIn 12 0 ((BoundedFormula.entry 5 10 12).imp ((BoundedFormula.entry 5 11 12).imp (.eq 10 11)))))
  let comp := BoundedFormula.allIn 9 1 (.allIn 10 0 (.allIn 11 0 ((BoundedFormula.entry 7 9 10).imp ((BoundedFormula.entry 5 10 11).imp (.entry 8 9 11)))))
  .allIn 5 2 (inj.imp (.allIn 6 0 (.exIn 7 3 (.exIn 8 3 (comp.conj (.entry 4 8 6))))))

private theorem holds_law (v : ℕ → M) : law.holds r v ↔ JonssonLaw r (v 0) (v 1) (v 2) (v 3) (v 4) := Iff.rfl

private theorem ground_law {ω X F : M} (op : Jonsson h ω X F) : JonssonLaw r X ω (h.functions X X) (h.functions ω X) F := by
  intro g hg inject z hz
  have fg := h.mem_functions.1 hg
  have ig : Injection h X X g := ⟨fg,fun a ha b hb eqn => inject a ha b hb _ (h.value_mem fg hb) (eqn ▸ h.entry_value fg ha) (h.entry_value fg hb)⟩
  obtain ⟨s,fs,ev⟩ := op.realizes g ig z hz
  have fc := h.compose_function fs fg
  refine ⟨s,h.mem_functions.2 fs,_,h.mem_functions.2 fc,?_,ev ▸ h.entry_value op.func (h.mem_functions.2 fc)⟩
  intro i hi a _ b _ ai ab
  have e := (h.compose_value fs hi (g:=g)).trans ((congrArg (h.value g) (h.value_eq_of_entry fs hi ai)).trans (h.value_eq_of_entry fg (by rw [← h.value_eq_of_entry fs hi ai]; exact h.value_mem fs hi) ab))
  exact e ▸ h.entry_value fc hi

include J in
/-- A fixed set with an ω-Jónsson operation has no omitted elements. -/
theorem onto_of_jonsson {ω X F : M} (op : Jonsson h ω X F)
    (xu : r X U) (ou : r ω U) (gu : r (h.functions X X) U) (su : r (h.functions ω X) U) (fu : r F U)
    (xfix : h.value j X = X) (ofix : h.value j ω = ω) (ifix : ∀ i, r i ω → h.value j i = i)
    (rcw : r (h.restrict j X) W) :
    ∀ x, r x X → ∃ a, r a X ∧ h.value j a = x := by
  let g := h.restrict j X
  have fx : IsFunction r X X g := h.restrict_function (fun a ha => xfix ▸ (J.mem (J.source _ xu _ ha) xu).1 ha)
  have gm := (J.image_functions xu xu gu rcw).2 (by simpa only [xfix] using fx)
  have ig : InjLaw r X g := by
    intro a ha b hb z _ ea eb
    have e := (h.value_eq_of_entry fx ha ea).trans (h.value_eq_of_entry fx hb eb).symm
    rw [show h.value g a = h.value j a from h.restrict_value _ ha,show h.value g b = h.value j b from h.restrict_value _ hb] at e
    exact J.map_injective (J.source _ xu _ ha) (J.source _ xu _ hb) e
  let v := ![X,ω,h.functions X X,h.functions ω X,F]
  let σ (k : ℕ) := Fin.ofNat' 5 k
  have tr := J.bounded law σ v (fun i => by fin_cases i <;> assumption)
  have im := (holds_law (r:=r) (h.value j ∘ v ∘ σ)).1 (tr.1 ((holds_law (r:=r) (v ∘ σ)).2 (ground_law op)))
  change JonssonLaw r (h.value j X) (h.value j ω) (h.value j (h.functions X X)) (h.value j (h.functions ω X)) (h.value j F) at im
  rw [xfix,ofix] at im
  intro x hx
  obtain ⟨s,st,v,vt,comp,out⟩ := im g gm ig x hx
  have seqf {z : M} (hz : r z (h.value j (h.functions ω X))) : IsFunction r ω X z := by
    have eqn := (J.image_functions ou xu su (J.target _ (h.value_mem J.func su) _ hz)).1 hz
    rwa [xfix,ofix] at eqn
  have fs := seqf st
  have fv := seqf vt
  have ss := h.mem_functions.2 fs
  have inU := J.source _ su _ ss
  have jf := J.map_function ou xu inU fs
  rw [xfix,ofix] at jf
  have eqn : v = h.value j s := by
    refine h.function_ext fv jf (fun i hi => ?_)
    have val := h.value_mem fs hi
    have e := h.value_eq_of_entry fv hi (comp _ hi _ val _ (h.value_mem fx val) (h.entry_value fs hi) (h.entry_value fx val))
    rw [show h.value g (h.value s i) = h.value j (h.value s i) from h.restrict_value _ val] at e
    have e' := J.map_value ou xu inU fs hi
    rw [ifix _ hi] at e'
    exact e.trans e'.symm
  refine ⟨h.value F s,h.value_mem op.func ss,?_⟩
  rw [← J.map_value su xu fu op.func ss,← eqn]
  exact h.value_eq_of_entry (J.map_function su xu fu op.func) vt out

end Cotorsion.GBC.Wilson.LocalEmbedding
