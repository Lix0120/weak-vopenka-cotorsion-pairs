import WvpCpc.GBC.ExtensionUnion
import WvpCpc.GBC.Salce

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X : Fields M}

/-- A maximal essential extension of X among the extensions on the fixed carrier. -/
theorem maximal_essential_extension (ring : RingAxioms h R) (hX : RightModule h R X) :
    let U := h.extensionCarrier (X 0) (h.functions (R 0) (X 0))
    ∃ E, BoundedExtension h R X U E ∧ ∀ T, BoundedExtension h R X U T → IsSubmodule h R E T → E 0 = T 0 := by
  intro U
  let Y := readFields h
  obtain ⟨P,mem⟩ := extension_set h R X U
  have in_set {i : M} (hi : r i P) : i = code h (Y i) ∧ BoundedExtension h R X U (Y i) := by
    obtain ⟨E,rfl,ex⟩ := (mem _).1 hi
    simpa only [Y,readFields_code] using (And.intro rfl ex : code h E = code h E ∧ _)
  have ex : BoundedExtension h R X U X := ⟨hX,fun _ hx => h.mem_unionPair.2 (Or.inl hx),IsSubmodule.refl X,Essential.identity ring hX⟩
  have base : r (code h X) P := (mem _).2 ⟨X,rfl,ex⟩
  let L := {z | IsSubmodule h R (Y (h.first z)) (Y (h.second z)) ∧ Y (h.first z) 0 ≠ Y (h.second z) 0}
  have fs (k : Fin 4) := h.classMap_first.comp h (readFields_class h k)
  have ss (k : Fin 4) := h.classMap_second.comp h (readFields_class h k)
  have eqs := (fs 0).equalizer h (ss 0)
  have ne : {z | Y (h.first z) 0 ≠ Y (h.second z) 0} ∈ classes := by
    let A := {z | Y (h.first z) 0 = Y (h.second z) 0}
    have c := h.comprehension ((Elementary.pred 0 0).neg : Elementary 1 1) (fun _ => A) (fun _ => eqs) Fin.elim0
    simpa [Elementary.classOf,A] using c
  have cls : L ∈ classes := h.and_class (submodule_class R (X := fun z => Y (h.first z)) (Y := fun z => Y (h.second z)) fs ss) ne
  have rel (a b : M) : Rel r L a b ↔ IsSubmodule h R (Y a) (Y b) ∧ Y a 0 ≠ Y b 0 := by simp [h.rel_iff,L]
  obtain ⟨m,hm,maxi⟩ := h.zorn P cls (fun x _ lt => ((rel x x).1 lt).2 rfl) (fun {a b c} ab bc => by
    obtain ⟨p,np⟩ := (rel _ _).1 ab
    obtain ⟨q,_⟩ := (rel _ _).1 bc
    refine (rel _ _).2 ⟨p.trans q,fun ac => np (h.extensional _ _ (fun z => ⟨p.subset z,fun hz => ?_⟩))⟩
    exact ac.symm ▸ q.subset _ hz) (fun C cp cmp => by
      by_cases n : ∃ i, r i C
      · obtain ⟨T,bt,inc⟩ := boundedExtension_union ring n (fun i hi => (in_set (cp i hi)).2) (fun i hi j hj => by
          rcases cmp _ hi _ hj with e | lt | gt
          · exact Or.inl (e ▸ IsSubmodule.refl _)
          · exact Or.inl ((rel _ _).1 lt).1
          · exact Or.inr ((rel _ _).1 gt).1)
        refine ⟨code h T,(mem _).2 ⟨T,rfl,bt⟩,fun i hi => ?_⟩
        have exi := in_set (cp _ hi)
        by_cases e : Y i 0 = T 0
        · exact Or.inl (exi.1.trans (congrArg (code h) ((inc i hi).eq_of_carrier exi.2.module bt.module e)))
        · exact Or.inr ((rel _ _).2 (by simpa only [Y,readFields_code] using And.intro (inc i hi) e))
      · exact ⟨code h X,base,fun i hi => (n ⟨i,hi⟩).elim⟩)
  refine ⟨Y m,(in_set hm).2,fun T bt inc => ?_⟩
  by_contra e
  exact maxi _ ((mem _).2 ⟨T,rfl,bt⟩) ((rel _ _).2 (by simpa only [Y,readFields_code] using And.intro inc e))

/-- In every GBC model, each right module over a unital ring embeds in an injective right module. -/
theorem exists_injective_extension (h : Model r classes) (R : RingFields M) (ring : RingAxioms h R)
    (X : Fields M) (hX : RightModule h R X) :
    ∃ I : Fields M, ∃ f : M, RightModule h R I ∧ Linear h (R 0) X I f ∧
      (∀ x, r x (X 0) → ∀ y, r y (X 0) → h.value f x = h.value f y → x = y) ∧
      ∀ (C : Fin 2 → Set M) (A : Fields M), RightModule h R A → Orthogonal h C R A I := by
  obtain ⟨I,ex,maxi⟩ := maximal_essential_extension ring hX
  refine ⟨I,h.identity (X 0),ex.module,ex.inclusion.linear hX,fun x hx y hy e => ?_,?_⟩
  · simpa only [h.identity_value hx,h.identity_value hy] using e
  · intro C A hA
    apply orthogonal_of_no_proper_essential ring ex.module _ C hA
    intro Y i hY lin mono ess y hy
    by_contra! proper
    obtain ⟨T,bt,inc,ne⟩ := ex.larger ring hX hY lin mono ess ⟨y,hy,proper⟩
    exact ne (maxi T bt inc)

/-- Salce's lemma for right modules over unital rings in every GBC model. -/
theorem complete_of_special_precovers {C : Fin 2 → Set M} (ring : RingAxioms h R) (pair : IsPair h C R)
    (pre : ∀ X : Fields M, RightModule h R X → SpecialPrecover h C R X) :
    evaluate h C AlgebraFormula.complete (ringList R) (R 0) := by
  apply complete_of_precovers ring pair pre
  intro X hX
  obtain ⟨I,f,hI,lin,inj,orth⟩ := exists_injective_extension h R ring X hX
  exact ⟨I,f,hI,lin,inj,orth C⟩

theorem complete_of_split_towers {C : Fin 2 → Set M} (ring : RingAxioms h R) (cls : ∀ i, C i ∈ classes) (pair : IsPair h C R)
    (splits : ∀ (X : Fields M), RightModule h R X → ∀ (c : Diagram.Choices h C R) (G : Set M),
      Diagram.IsRecursion c (cls 0) X G → ∃ a, OrdinalIn r a ∧ HasSection h C R (Diagram.towerObject h G (h.successor a))
        (Diagram.towerObject h G a) (Diagram.towerMap h G a (h.successor a))) :
    evaluate h C AlgebraFormula.complete (ringList R) (R 0) :=
  complete_of_special_precovers ring pair (special_precovers_of_split_towers ring cls pair splits)

end Cotorsion.GBC.InternalModule
