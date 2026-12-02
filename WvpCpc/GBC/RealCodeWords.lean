import WvpCpc.GBC.CountableGraphSize
import WvpCpc.GBC.WilsonRepresentatives

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

theorem RealCode.pull {S T : M} (c : N.RealCode T) {f : M → M} (cf : h.ClassMap f)
    (m : ∀ x, r x S → r (f x) T) (i : ∀ x, r x S → ∀ y, r y S → f x=f y → x=y) : N.RealCode S := by
  obtain ⟨g,cg,sub,inj⟩ := c
  exact ⟨g ∘ f,cf.comp h cg,fun x hx => sub _ (m _ hx),fun x hx y hy e => i _ hx _ hy (inj _ (m _ hx) _ (m _ hy) e)⟩

theorem RealCode.of_surj {S T : M} (c : N.RealCode S) {f : M → M} (cf : h.ClassMap f)
    (onto : ∀ y, r y T → ∃ x, r x S ∧ f x=y) : N.RealCode T := by
  obtain ⟨g,cg,ev⟩ := ModelOps.partial_inverse h cf S
  exact c.pull N cg (fun y hy => (ev _ (onto _ hy)).1) (fun x hx y hy e => (ev _ (onto _ hx)).2.symm.trans ((congrArg f e).trans (ev _ (onto _ hy)).2))

private def rowClass (f : M → M) : Set M :=
  {p | r (h.first (h.second p)) (h.domain (h.first p)) ∧ r (h.second (h.second p)) (f (h.value (h.first p) (h.first (h.second p))))}

private theorem rowClass_mem {f : M → M} (cf : h.ClassMap f) : rowClass (h:=h) f ∈ classes :=
  h.class_conj ((h.classMap_second.comp h h.classMap_first).membership h (h.classMap_first.comp h h.classMap_domain))
    ((h.classMap_second.comp h h.classMap_second).membership h ((h.classMap_first.apply h (h.classMap_second.comp h h.classMap_first)).comp h cf))

private def rows {f : M → M} (cf : h.ClassMap f) (w : M) := h.classSection (rowClass_mem cf) w (h.product N.set N.set)

private theorem mem_rows {f : M → M} (cf : h.ClassMap f) {w i j : M} (hi : r i (h.domain w)) (iw : r i N.set) (jw : r j N.set) :
    r (h.opair i j) (N.rows cf w) ↔ r j (f (h.value w i)) := by
  simp only [rows,h.mem_classSection,h.pair_mem_product,rowClass,Set.mem_setOf_eq,h.first_pair,h.second_pair,hi,iw,jw,and_self,true_and]

theorem RealCode.words {S : M} (c : N.RealCode S) : N.RealCode (N.words S) := by
  obtain ⟨f,cf,sub,inj⟩ := c
  have cr := (h.classMap_classSection (rowClass_mem cf) h.classMap_id (h.classMap_const (h.product N.set N.set)))
  apply (N.realCode_power_nat.product N N.realCode_power_square).pull N (h.classMap_domain.pair h cr)
  · intro w hw
    obtain ⟨n,wn,fw⟩ := N.mem_words.1 hw
    refine h.pair_mem_product.2 ⟨(h.mem_powerSet _ _).2 ?_,(h.mem_powerSet _ _).2 (fun p hp => ((h.mem_classSection _).1 hp).1)⟩
    rw [h.domain_of_function fw]
    exact N.ordinal.1 n wn
  · intro w hw v hv e
    obtain ⟨dom,eq⟩ := h.opair_inj e
    obtain ⟨wn,W⟩ := N.word_domain hw
    obtain ⟨_,V⟩ := N.word_domain hv
    have V' : IsFunction r (h.domain w) S v := dom.symm ▸ V
    apply h.function_ext W V'
    intro i hi
    have i' := dom ▸ hi
    have iw := N.ordinal.1 _ wn _ hi
    have wi := h.value_mem W hi
    have vi := h.value_mem V' hi
    apply inj _ wi _ vi
    apply h.extensional
    intro j
    have m (jw : r j N.set) := (N.mem_rows cf hi iw jw).symm.trans ((congrArg (fun z => r (h.opair i j) z) eq).to_iff.trans (N.mem_rows cf i' iw jw))
    exact ⟨fun jw => (m (sub _ wi _ jw)).1 jw,fun jw => (m (sub _ vi _ jw)).2 jw⟩

/-- A model-coded sequence of reals is coded by a real in the model. -/
theorem RealCode.sequences {S : M} (c : N.RealCode S) : N.RealCode (h.functions N.set S) := by
  obtain ⟨f,cf,sub,inj⟩ := c
  have cr := h.classMap_classSection (rowClass_mem cf) h.classMap_id (h.classMap_const (h.product N.set N.set))
  apply N.realCode_power_square.pull N cr (fun _ _ => (h.mem_powerSet _ _).2 (fun _ hp => ((h.mem_classSection _).1 hp).1))
  intro w hw v hv e
  have W := h.mem_functions.1 hw
  have V := h.mem_functions.1 hv
  apply h.function_ext W V
  intro i hi
  have wi := h.value_mem W hi
  have vi := h.value_mem V hi
  apply inj _ wi _ vi
  apply h.extensional
  intro j
  have m (jw : r j N.set) := (N.mem_rows cf ((h.domain_of_function W).symm ▸ hi) hi jw).symm.trans
    ((congrArg (fun z => r (h.opair i j) z) e).to_iff.trans (N.mem_rows cf ((h.domain_of_function V).symm ▸ hi) hi jw))
  exact ⟨fun jw => (m (sub _ wi _ jw)).1 jw,fun jw => (m (sub _ vi _ jw)).2 jw⟩

end
end Cotorsion.GBC.Wilson.NaturalNumbers
