import WvpCpc.GBC.FiniteExceptions
import WvpCpc.GBC.AdicApproximation
import WvpCpc.GBC.WilsonRelations

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
noncomputable section
open scoped Classical

theorem finite_of_class_injection {X Y : M} (small : ∃ n, N.HasSize Y n) {g : M → M}
    (cg : h.ClassMap g) (maps : ∀ x, r x X → r (g x) Y)
    (inj : ∀ x, r x X → ∀ y, r y X → g x = g y → x = y) : ∃ n, N.HasSize X n := by
  obtain ⟨n,hn,f,_,onto⟩ := small
  obtain ⟨_,back,_⟩ := onto.section_injection
  obtain ⟨_,u,fu,ev,_⟩ := cg.onSet h X
  have uinj : Injection h X Y u := ⟨h.IsFunction_of_values fu (fun x m => (ev _ m).symm ▸ maps x m),
    fun x mx y my e => inj x mx y my (((ev _ mx).symm.trans e).trans (ev _ my))⟩
  exact N.hasSize_of_injection hn (uinj.then_inj back)

private theorem finite_split {X m : M} (hm : r m N.set) {q : M → M} (cq : h.ClassMap q)
    (below : ∀ x, r x X → r (q x) m) {P : M → Prop} (cP : {x | P x} ∈ classes)
    (inj : ∀ x, r x X → ∀ y, r y X → q x=q y → (P x ↔ P y) → x=y) : ∃ n, N.HasSize X n := by
  let k : N.Element := ⟨m,hm⟩
  let v (x : M) := if P x then N.plus m (q x) else q x
  have cv : h.ClassMap v := Model.ClassMap.ite h cP (N.plus_class (h.classMap_const m) cq) cq
  let a (x : M) (mx : r x X) : N.Element := ⟨q x,N.ordinal.1 _ hm _ (below x mx)⟩
  have lower (x : M) (mx : r x X) : ¬r (N.plus m (q x)) m := by
    rcases N.le_add k (a x mx) with le | eq
    · exact fun lt => h.mem_irrefl m ((Model.ordinal_mem N.ordinal hm).1 _ lt _ le)
    · have e : m = N.plus m (q x) := congrArg Subtype.val eq
      exact fun lt => h.mem_irrefl m (by rwa [← e] at lt)
  obtain ⟨_,f,ff,ev,_⟩ := cv.onSet h X
  apply N.hasSize_of_injection (X := X) (f := f) (k+k).2
  constructor
  · apply h.IsFunction_of_values ff
    intro x mx
    rw [ev _ mx]
    change r (if P x then _ else _) _
    split_ifs
    · change r (k+a x mx).1 (k+k).1
      rw [add_comm k (a x mx)]
      exact N.plus_lt (a := a x mx) (b := k) (below x mx) k
    · exact (N.le_add k k).elim (fun lt => (Model.ordinal_mem N.ordinal (k+k).2).1 k.1 lt _ (below x mx))
        (fun eq => eq ▸ below x mx)
  · intro x mx y my eq
    have e := ((ev x mx).symm.trans eq).trans (ev y my)
    by_cases px : P x <;> by_cases py : P y <;> simp only [v,px,py,if_true,if_false] at e
    · exact inj x mx y my (N.plus_left_cancel hm (a x mx).2 (a y my).2 e) (iff_of_true px py)
    · exact (lower x mx (e.symm ▸ below y my)).elim
    · exact (lower y my (e ▸ below x mx)).elim
    · exact inj x mx y my e (iff_of_false px py)

private theorem finite_power_ordinal {n : M} (hn : r n N.set) : ∃ m, N.HasSize (h.powerSet n) m := by
  have c : {t | ∃ m, N.HasSize (h.powerSet t) m} ∈ classes :=
    h.exists_class (N.hasSize_class (h.classMap_first.comp h power_class) h.classMap_second)
  refine N.induction_class c ?_ ?_ n hn
  · let one := h.successor h.emptySet
    have m0 : r h.emptySet one := (h.mem_successor _ _).2 (Or.inl rfl)
    have same (x : M) (mx : r x (h.powerSet h.emptySet)) := h.extensional x h.emptySet (fun i =>
      ⟨(h.mem_powerSet _ _).1 mx i, fun m => (h.not_mem_empty _ m).elim⟩)
    obtain ⟨_,f,ff,ev,_⟩ := (h.classMap_const h.emptySet).onSet h (h.powerSet h.emptySet)
    exact N.hasSize_of_injection (N.succ N.zero_mem) (show Injection h _ one f from
      ⟨h.IsFunction_of_values ff (fun x mx => (ev x mx).symm ▸ m0),fun x mx y my _ => (same x mx).trans (same y my).symm⟩)
  · intro t _ ih
    obtain ⟨m,hm,_,_,onto⟩ := ih
    obtain ⟨f,j,_⟩ := onto.section_injection
    let q (x : M) := h.value f (h.interSet x t)
    have ct := h.classMap_interSet h.classMap_id (h.classMap_const t)
    have mt (x : M) : r (h.interSet x t) (h.powerSet t) := (h.mem_powerSet _ _).2 (fun _ mx => (h.mem_interSet.1 mx).2)
    apply N.finite_split hm ((h.classMap_const f).apply h ct) (fun x _ => h.value_mem j.func (mt x))
      ((h.classMap_const t).membership h h.classMap_id)
    intro x mx y my eq iff
    have small := j.inj _ (mt x) _ (mt y) eq
    apply h.extensional
    intro i
    by_cases it : i=t
    · exact it ▸ iff
    · have sub (u : M) (mu : r u (h.powerSet (h.successor t))) (mi : r i u) : r i t :=
        ((h.mem_successor _ _).1 ((h.mem_powerSet _ _).1 mu i mi)).resolve_left it
      exact ⟨fun mi => (h.mem_interSet.1 (small ▸ (h.mem_interSet.2 ⟨mi,sub _ mx mi⟩))).1,
        fun mi => (h.mem_interSet.1 (small.symm ▸ (h.mem_interSet.2 ⟨mi,sub _ my mi⟩))).1⟩

/-- The power set of an internally finite set is internally finite. -/
theorem finite_powerSet {X n : M} (finite : N.HasSize X n) : ∃ m, N.HasSize (h.powerSet X) m := by
  obtain ⟨hn,f,_,onto⟩ := finite
  let c := ((h.classMap_const f).apply h h.classMap_second).membership h h.classMap_first
  let pre (s : M) := h.classSection c s n
  have mem (i s : M) : r i (pre s) ↔ r i n ∧ r (h.value f i) s := by
    simp only [pre,h.mem_classSection,c,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  apply N.finite_of_class_injection (N.finite_power_ordinal hn) (h.classMap_classSection c h.classMap_id (h.classMap_const n))
    (fun s _ => (h.mem_powerSet _ _).2 (fun i mi => ((mem i s).1 mi).1))
  intro s ms t mt eq
  change pre s = pre t at eq
  apply h.extensional
  intro x
  by_cases mx : r x X
  · obtain ⟨i,mi,rfl⟩ := onto.onto x mx
    have iff : r i (pre s) ↔ r i (pre t) := by rw [eq]
    simpa only [mem,mi,true_and] using iff
  · exact iff_of_false (fun m => mx ((h.mem_powerSet _ _).1 ms x m)) (fun m => mx ((h.mem_powerSet _ _).1 mt x m))

end
end Cotorsion.GBC.Wilson.NaturalNumbers
