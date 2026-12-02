import WvpCpc.GBC.FiniteCardinality
import WvpCpc.GBC.FreeModuleSupport

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)

theorem HasSize.not_lt_of_injection {X Y m n f : M} (sx : N.HasSize X m) (sy : N.HasSize Y n)
    (i : Injection h X Y f) : ¬r n m := by
  obtain ⟨hm,_,a,_⟩ := sx
  obtain ⟨hn,_,_,b⟩ := sy
  obtain ⟨_,j,_⟩ := b.section_injection
  exact fun lt => N.not_injection_of_lt hn (Model.ordinal_mem N.ordinal hm) lt _ ((a.then_inj i).then_inj j)

/-- Above one stage of a countably directed system the finite supports have constant size. -/
theorem exists_maximal_finiteCard {D : M} (ne : ∃ d, r d D) {S : M → M} (cS : h.ClassMap S)
    (finite : ∀ d, r d D → ∃ n, N.HasSize (S d) n) (le : M → M → Prop)
    (directed : ∀ z, IsFunction r N.set D z → ∃ A, r A D ∧ ∀ n, r n N.set → le (h.value z n) A)
    (mono : ∀ d, r d D → ∀ e, r e D → le d e → ∃ t, Injection h (S d) (S e) t) :
    ∃ A, r A D ∧ (∀ d, r d D → ¬r (N.finiteCard (S A)) (N.finiteCard (S d))) ∧
      ∀ e, r e D → le A e → N.finiteCard (S e) = N.finiteCard (S A) := by
  classical
  obtain ⟨a,ha⟩ := ne
  let size (d : M) := N.finiteCard (S d)
  have cs : h.ClassMap size := cS.comp h N.finiteCard_class
  have sz (d : M) (hd : r d D) : N.HasSize (S d) (size d) := N.hasSize_finiteCard (finite d hd)
  obtain ⟨pick,cpick,pre⟩ := ModelOps.partial_inverse h cs D
  let choose (n : M) := if r (pick n) D then pick n else a
  have cc : h.ClassMap choose := Model.ClassMap.ite h (cpick.membership h (h.classMap_const D)) cpick (h.classMap_const a)
  obtain ⟨_,z,fz,ev,_⟩ := cc.onSet h N.set
  have zD : IsFunction r N.set D z := h.IsFunction_of_values fz (fun n hn => by
    rw [ev n hn]
    by_cases m : r (pick n) D
    · simpa only [choose,if_pos m] using m
    · simpa only [choose,if_neg m] using ha)
  obtain ⟨A,hA,bound⟩ := directed z zD
  have maxSize (d : M) (hd : r d D) : ¬r (size A) (size d) := by
    obtain ⟨m,e⟩ := pre (size d) ⟨d,hd,rfl⟩
    have nat := (sz d hd).1
    have ze := (ev (size d) nat).trans (if_pos m : choose (size d) = pick (size d))
    obtain ⟨_,inj⟩ := mono (pick (size d)) m A hA (ze ▸ bound (size d) nat)
    rw [← e]
    exact HasSize.not_lt_of_injection N (sz _ m) (sz A hA) inj
  refine ⟨A,hA,maxSize,fun e he ae => ?_⟩
  obtain ⟨_,inj⟩ := mono A hA e he ae
  rcases h.ordinal_trichotomy (Model.ordinal_mem N.ordinal (sz e he).1)
      (Model.ordinal_mem N.ordinal (sz A hA).1) with lt | eq | gt
  · exact (HasSize.not_lt_of_injection N (sz A hA) (sz e he) inj lt).elim
  · exact eq
  · exact (maxSize e he gt).elim

end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (k : Coefficients h)

theorem support_hasSize {I v : M} (hv : r v (coefficients k I)) :
    k.naturals.HasSize (support k I v) (k.naturals.finiteCard (support k I v)) := by
  obtain ⟨_,w,mw,cover⟩ := (mem_carrier k.naturals _).1 hv
  exact k.naturals.hasSize_of_subset_word mw (fun i hi =>
    cover i ((mem_support k).1 hi).1 ((mem_support k).1 hi).2)

/-- If two finite supports have the same size, a restriction whose image covers
the smaller stage restricts to a bijection of supports. -/
theorem bijection_of_support_cover {A B n : M} (a : k.naturals.HasSize A n) (b : k.naturals.HasSize B n)
    {F : M → M} (cF : h.ClassMap F) (cover : ∀ y, r y A → ∃ x, r x B ∧ F x = y) :
    ∃ f, Injection h B A f ∧ Surjection h B A f ∧ ∀ x, r x B → h.value f x = F x := by
  obtain ⟨g,j,back⟩ := support_injection cF cover
  have s := k.naturals.injection_onto_of_size a b j
  obtain ⟨_,f,ff,ev,_⟩ := cF.onSet h B
  have inv (x : M) (hx : r x B) : r (F x) A ∧ h.value g (F x) = x := by
    obtain ⟨y,hy,e⟩ := s.onto x hx
    rw [← e,back y hy]
    exact ⟨hy,rfl⟩
  have func := h.IsFunction_of_values ff (fun x hx => (ev x hx).symm ▸ (inv x hx).1)
  refine ⟨f,⟨func,?_⟩,⟨func,?_⟩,ev⟩
  · intro x hx y hy e
    rw [ev x hx,ev y hy] at e
    exact (inv x hx).2.symm.trans ((congrArg (h.value g) e).trans (inv y hy).2)
  · intro y hy
    obtain ⟨x,hx,e⟩ := cover y hy
    exact ⟨x,hx,(ev x hx).trans e⟩

/-- Above a stage of maximal support, all restrictions are bijections of supports. -/
theorem exists_stable_support {D : M} (ne : ∃ d, r d D)
    {B V : M → M} (cB : h.ClassMap B) (cV : h.ClassMap V)
    (vec : ∀ d, r d D → r (V d) (coefficients k (B d))) (le : M → M → Prop)
    (directed : ∀ z, IsFunction r k.naturals.set D z → ∃ a, r a D ∧ ∀ n, r n k.naturals.set → le (h.value z n) a)
    (F : M → M → M → M) (cF : ∀ d e, h.ClassMap (F d e))
    (cover : ∀ d, r d D → ∀ e, r e D → le d e → ∀ j, r j (support k (B d) (V d)) →
      ∃ i, r i (support k (B e) (V e)) ∧ F d e i = j) :
    ∃ a, r a D ∧ ∀ d, r d D → le a d → ∀ e, r e D → le a e → le d e →
      ∃ f, Injection h (support k (B e) (V e)) (support k (B d) (V d)) f ∧
        Surjection h (support k (B e) (V e)) (support k (B d) (V d)) f ∧
        ∀ x, r x (support k (B e) (V e)) → h.value f x = F d e x := by
  let S (d : M) := support k (B d) (V d)
  have sz (d : M) (hd : r d D) := support_hasSize k (vec d hd)
  obtain ⟨a,ha,_,stable⟩ := k.naturals.exists_maximal_finiteCard (S := S) ne (support_class k cB cV)
    (fun d hd => ⟨_,sz d hd⟩) le directed (fun d hd e he de => by
      obtain ⟨f,hf,_⟩ := support_injection (cF d e) (cover d hd e he de)
      exact ⟨f,hf⟩)
  refine ⟨a,ha,fun d hd ad e he ae de => ?_⟩
  have ed := (stable e he ae).trans (stable d hd ad).symm
  exact bijection_of_support_cover k (sz d hd) (ed ▸ sz e he) (cF d e) (cover d hd e he de)

end Cotorsion.GBC.InternalModule.FreeModule
