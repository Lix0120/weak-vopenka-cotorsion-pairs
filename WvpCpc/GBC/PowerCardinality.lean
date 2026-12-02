import WvpCpc.GBC.CardinalBounds
import WvpCpc.GBC.FiniteArguments

namespace Cotorsion.GBC.Wilson.CardLE
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

theorem power_mono {X Y : M} (le : CardLE h X Y) : CardLE h (h.powerSet X) (h.powerSet Y) := by
  obtain ⟨f,fi⟩ := le
  let cf := (h.classMap_const f).apply h h.classMap_id
  apply of_classMap (h.classMap_classImage cf h.classMap_id)
  · intro A mA
    exact (h.mem_powerSet _ _).2 (fun y my => by
      obtain ⟨x,mx,rfl⟩ := (h.mem_classImage cf _ _).1 my
      exact h.value_mem fi.func ((h.mem_powerSet _ _).1 mA _ mx))
  · intro A mA B mB e
    have sub {a b : M} (ma : r a (h.powerSet X)) (mb : r b (h.powerSet X)) (eq : h.classImage cf a=h.classImage cf b) : SubsetOf r a b := by
      intro x mx
      have m : r (h.value f x) (h.classImage cf a) := (h.mem_classImage cf _ _).2 ⟨x,mx,rfl⟩
      obtain ⟨y,my,same⟩ := (h.mem_classImage cf _ _).1 (eq ▸ m : r (h.value f x) (h.classImage cf b))
      exact fi.inj _ ((h.mem_powerSet _ _).1 mb _ my) _ ((h.mem_powerSet _ _).1 ma _ mx) same ▸ my
    exact h.extensional _ _ (fun x => ⟨sub mA mB e x,sub mB mA e.symm x⟩)

/-- A function with values in P(Z) is a subset of X × Z. -/
theorem functions_power {X Y Z : M} (le : CardLE h Y (h.powerSet Z)) :
    CardLE h (h.functions X Y) (h.powerSet (h.product X Z)) := by
  obtain ⟨i,fi⟩ := le
  let test := (h.classMap_second.comp h h.classMap_second).membership h
    ((h.classMap_const i).apply h (h.classMap_first.apply h (h.classMap_second.comp h h.classMap_first)))
  let code (f : M) := h.classSection test f (h.product X Z)
  have mem (f x z : M) : r (h.opair x z) (code f) ↔ (r x X ∧ r z Z) ∧ r z (h.value i (h.value f x)) := by
    simp only [code,h.mem_classSection,h.pair_mem_product,Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair]
  apply of_classMap (h.classMap_classSection test h.classMap_id (h.classMap_const (h.product X Z)))
  · intro f _
    exact (h.mem_powerSet _ _).2 (fun _ m => ((h.mem_classSection test).1 m).1)
  · intro f mf g mg e
    have ff := h.mem_functions.1 mf
    have fg := h.mem_functions.1 mg
    apply h.function_ext ff fg
    intro x mx
    apply fi.inj _ (h.value_mem ff mx) _ (h.value_mem fg mx)
    apply h.extensional
    intro z
    by_cases mz : r z Z
    · have ef : r (h.opair x z) (code f) ↔ r (h.opair x z) (code g) := (congrArg (fun a => r (h.opair x z) a) e).to_iff
      simpa only [mem,mx,mz,and_self,true_and] using ef
    · exact iff_of_false (fun m => mz ((h.mem_powerSet _ _).1 (h.value_mem fi.func (h.value_mem ff mx)) _ m))
        (fun m => mz ((h.mem_powerSet _ _).1 (h.value_mem fi.func (h.value_mem fg mx)) _ m))

theorem power_power_bound (N : NaturalNumbers h) {κ X Y : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (a : CardLE h X κ) (b : CardLE h Y (h.powerSet κ)) : CardLE h (h.functions X Y) (h.powerSet κ) :=
  (functions_power b).trans (power_mono ((a.prod (of_subset (fun _ m => m))).trans (ModelOps.square_injection h N ok inf)))

theorem product_power_bound (N : NaturalNumbers h) {κ X Y : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (cx : CardLE h X (h.powerSet κ)) (cy : CardLE h Y (h.powerSet κ)) : CardLE h (h.product X Y) (h.powerSet κ) := by
  let T := h.powerSet κ
  have enc : CardLE h (h.product T T) (h.functions (h.natOrdinal 2) T) := by
    apply of_classMap (h.finFunction_class (x:=![h.first,h.second]) (fun i => by fin_cases i <;> first | exact h.classMap_first | exact h.classMap_second))
    · intro p mp
      obtain ⟨a,ma,b,mb,rfl⟩ := h.mem_product.1 mp
      apply h.mem_functions.2 (h.finFunction_function ?_)
      intro i
      fin_cases i
      · change r (h.first (h.opair a b)) T
        simpa only [h.first_pair] using ma
      · change r (h.second (h.opair a b)) T
        simpa only [h.second_pair] using mb
    · intro p mp q mq e
      obtain ⟨a,ma,b,mb,rfl⟩ := h.mem_product.1 mp
      obtain ⟨x,mx,y,my,rfl⟩ := h.mem_product.1 mq
      let f (z : M) : Fin 2 → M := fun i => (![h.first,h.second] : Fin 2 → M → M) i z
      have val (p : M) (mp : r p (h.product T T)) (i : Fin 2) : h.value (h.finFunction (f p)) (h.natOrdinal i.val)=f p i := by
        apply h.finFunction_value (X:=T)
        intro j
        obtain ⟨a,ma,b,mb,rfl⟩ := h.mem_product.1 mp
        fin_cases j
        · change r (h.first (h.opair a b)) T
          simpa only [h.first_pair] using ma
        · change r (h.second (h.opair a b)) T
          simpa only [h.second_pair] using mb
      have eq (i : Fin 2) : f (h.opair a b) i=f (h.opair x y) i :=
        (val _ (h.pair_mem_product.2 ⟨ma,mb⟩) i).symm.trans ((congrArg (fun g => h.value g (h.natOrdinal i.val)) e).trans
          (val _ (h.pair_mem_product.2 ⟨mx,my⟩) i))
      have first : h.first (h.opair a b)=h.first (h.opair x y) := eq 0
      have second : h.second (h.opair a b)=h.second (h.opair x y) := eq 1
      exact congrArg₂ h.opair (by simpa only [h.first_pair] using first) (by simpa only [h.second_pair] using second)
  have two : SubsetOf r (h.natOrdinal 2) κ := fun x mx => inf x (N.ordinal.1 _ (N.succ (N.succ N.zero)) _ mx)
  exact ((cx.prod cy).trans enc).trans (power_power_bound N ok inf (of_subset two) (of_subset (fun _ m => m)))

theorem words_power_bound (N : NaturalNumbers h) {κ X : M} (ok : OrdinalIn r κ) (inf : SubsetOf r N.set κ)
    (le : CardLE h X (h.powerSet κ)) : CardLE h (N.words X) (h.powerSet κ) := by
  obtain ⟨f,fi⟩ := le
  let test := (h.classMap_second.comp h h.classMap_second).membership h
    ((h.classMap_const f).apply h (h.classMap_first.apply h (h.classMap_second.comp h h.classMap_first)))
  let row (w : M) := h.classSection test w (h.product N.set κ)
  have cr : h.ClassMap row := h.classMap_classSection test h.classMap_id (h.classMap_const _)
  have mem {w i j : M} (mi : r i N.set) (mj : r j κ) : r (h.opair i j) (row w) ↔ r j (h.value f (h.value w i)) := by
    simp only [row,h.mem_classSection,h.pair_mem_product,Set.mem_setOf_eq,Function.comp_apply,h.first_pair,h.second_pair,mi,mj,and_self,true_and]
  have enc : CardLE h (N.words X) (h.product (h.powerSet κ) (h.powerSet (h.product N.set κ))) := by
    apply of_classMap (h.classMap_domain.pair h cr)
    · intro w mw
      have n := (N.word_domain mw).1
      exact h.pair_mem_product.2 ⟨(h.mem_powerSet _ _).2 (fun i mi => inf i (N.ordinal.1 _ n i mi)),
        (h.mem_powerSet _ _).2 (fun _ m => ((h.mem_classSection test).1 m).1)⟩
    · intro w mw v mv e
      obtain ⟨domain,rows⟩ := h.opair_inj e
      obtain ⟨wn,fw⟩ := N.word_domain mw
      obtain ⟨_,fv⟩ := N.word_domain mv
      change h.domain w=h.domain v at domain
      have fv' : IsFunction r (h.domain w) X v := domain.symm ▸ fv
      apply h.function_ext fw fv'
      intro i mi
      have mn := N.ordinal.1 _ wn i mi
      have wx := h.value_mem fw mi
      have vx := h.value_mem fv' mi
      apply fi.inj _ wx _ vx
      apply h.extensional
      intro j
      by_cases jκ : r j κ
      · exact (mem mn jκ).symm.trans ((congrArg (fun s => r (h.opair i j) s) rows).to_iff.trans (mem mn jκ))
      · exact iff_of_false (fun m => jκ ((h.mem_powerSet _ _).1 (h.value_mem fi.func wx) _ m))
          (fun m => jκ ((h.mem_powerSet _ _).1 (h.value_mem fi.func vx) _ m))
  exact enc.trans (product_power_bound N ok inf (of_subset (fun _ m => m)) (power_mono
    (((of_subset inf).prod (of_subset (fun _ m => m))).trans (ModelOps.square_injection h N ok inf))))

end
end Cotorsion.GBC.Wilson.CardLE
