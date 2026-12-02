import WvpCpc.GBC.MaterialHierarchy
import Mathlib.Tactic.FinCases

namespace Cotorsion.GBC
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)}

def MeetsFiber (r : M → M → Prop) (F : Set M) (x v : M) : Prop := ∃ y, r y v ∧ Rel r F x y

def FirstLevel (r : M → M → Prop) (F H : Set M) (x i v : M) : Prop :=
  Rel r H i v ∧ MeetsFiber r F x v ∧ ∀ j, r j i → ∀ w, Rel r H j w → ¬ MeetsFiber r F x w

def FiberIn (r : M → M → Prop) (F : Set M) (x v t : M) : Prop := ∀ y, r y t ↔ r y v ∧ Rel r F x y

def Selected (r : M → M → Prop) (F H C : Set M) (x y : M) : Prop :=
  ∃ i v t, FirstLevel r F H x i v ∧ FiberIn r F x v t ∧ r y t ∧ Rel r C t y

namespace Elementary
variable {k n : ℕ} (r : M → M → Prop) (K : Fin k → Set M) (v : Fin n → M)

def meetsFiber (F : Fin k) (x v : Fin n) : Elementary k n := ex ((mem 0 v.succ).conj (relation F x.succ 0))
def firstLevel (F H : Fin k) (x i v : Fin n) : Elementary k n :=
  (relation H i v).conj ((meetsFiber F x v).conj (all ((mem 0 i.succ).imp
    (all ((relation H 1 0).imp (meetsFiber F x.succ.succ 0).neg)))))
def fiberIn (F : Fin k) (x v t : Fin n) : Elementary k n :=
  all ((mem 0 t.succ).iff ((mem 0 v.succ).conj (relation F x.succ 0)))
def selected (F H C : Fin k) (x y : Fin n) : Elementary k n :=
  ex (ex (ex ((firstLevel F H x.succ.succ.succ (Fin.succ (Fin.succ 0)) 1).conj
    ((fiberIn F x.succ.succ.succ 1 0).conj ((mem y.succ.succ.succ 0).conj (relation C 0 y.succ.succ.succ))))))
def selectedGraph (F H C : Fin k) (z : Fin n) : Elementary k n :=
  ex (ex ((ordered 1 0 z.succ.succ).conj (selected F H C 1 0)))

@[simp] theorem realize_meetsFiber (F : Fin k) (x z : Fin n) : (meetsFiber F x z).realize r K v ↔ MeetsFiber r (K F) (v x) (v z) := by simp [meetsFiber,MeetsFiber,realize]
@[simp] theorem realize_firstLevel (F H : Fin k) (x i z : Fin n) :
    (firstLevel F H x i z).realize r K v ↔ FirstLevel r (K F) (K H) (v x) (v i) (v z) := by simp [firstLevel,FirstLevel,realize]
@[simp] theorem realize_fiberIn (F : Fin k) (x z t : Fin n) : (fiberIn F x z t).realize r K v ↔ FiberIn r (K F) (v x) (v z) (v t) := by simp [fiberIn,FiberIn,realize]
@[simp] theorem realize_selected (F H C : Fin k) (x y : Fin n) : (selected F H C x y).realize r K v ↔ Selected r (K F) (K H) (K C) (v x) (v y) := by
  simp only [selected,Selected,realize_ex,realize_conj,realize_firstLevel,realize_fiberIn,realize_relation,realize,Fin.cons_zero,Fin.cons_succ]
  rfl
@[simp] theorem realize_selectedGraph (F H C : Fin k) (z : Fin n) : (selectedGraph F H C z).realize r K v ↔
    ∃ x y, OrderedPair r x y (v z) ∧ Selected r (K F) (K H) (K C) x y := by simp [selectedGraph]

end Elementary

namespace Model
variable (h : Model r classes)
include h in
theorem fiber_exists {F : Set M} (hF : F ∈ classes) (x v : M) : ∃ t, FiberIn r F x v t := by
  let φ : Elementary 1 2 := Elementary.relation 0 1 0
  simpa only [φ,FiberIn,Elementary.realize_relation,Fin.cons_one,Fin.cons_zero,Matrix.cons_val_zero] using
    h.separate φ (fun _ => F) (fun _ => hF) ![x] v

include h in
theorem uniformize_of_firstLevel {F H : Set M} (hF : F ∈ classes) (hH : H ∈ classes)
    (ex : ∀ x, (∃ y, Rel r F x y) → ∃ i v, FirstLevel r F H x i v)
    (uniq : ∀ x i j u v, FirstLevel r F H x i u → FirstLevel r F H x j v → u = v) :
    ∃ G ∈ classes, G ⊆ F ∧ ∀ x, (∃ y, Rel r F x y) → ∃! y, Rel r G x y := by
  obtain ⟨C,hC,hchoice⟩ := h.globalChoice
  let K : Fin 3 → Set M := ![F,H,C]
  let φ : Elementary 3 1 := Elementary.selectedGraph 0 1 2 0
  let v : Fin 0 → M := Fin.elim0
  let G := φ.classOf r K v
  have hK (i : Fin 3) : K i ∈ classes := by fin_cases i <;> first | exact hF | exact hH | exact hC
  have hg (p : M) : p ∈ G ↔ ∃ x y, OrderedPair r x y p ∧ Selected r F H C x y :=
    Elementary.realize_selectedGraph r K (Fin.cons p v) 0 1 2 0
  have hr (x y : M) : Rel r G x y ↔ Selected r F H C x y := by
    rw [h.rel_iff,hg]
    constructor
    · rintro ⟨a,b,e,hs⟩
      obtain ⟨rfl,rfl⟩ := h.opair_inj (h.ordered_iff.1 e)
      exact hs
    · exact fun hs => ⟨x,y,h.is_opair _ _,hs⟩
  refine ⟨G,h.comprehension _ _ hK _,?_,?_⟩
  · intro z hz
    obtain ⟨x,y,e,i,v,t,_,ht,hy,_⟩ := (hg z).1 hz
    exact h.ordered_iff.1 e ▸ (h.rel_iff F).1 ((ht y).1 hy).2
  · intro x hx
    obtain ⟨i,v,hi⟩ := ex x hx
    obtain ⟨t,ht⟩ := h.fiber_exists hF x v
    obtain ⟨y,hy⟩ := hi.2.1
    obtain ⟨b,hb,hcb,hu⟩ := hchoice t ⟨y,(ht y).2 hy⟩
    refine ⟨b,(hr _ _).2 ⟨i,v,t,hi,ht,hb,hcb⟩,?_⟩
    intro c hc
    obtain ⟨j,w,s,hj,hs,_,hcs⟩ := (hr _ _).1 hc
    obtain rfl := uniq x i j v w hi hj
    obtain rfl := h.extensional s t (fun z => (hs z).trans (ht z).symm)
    exact hu _ hcs

end Model

private theorem firstLevel_material {F : Set ZFSet.{u}} (x i v : ZFSet.{u}) : FirstLevel MaterialMem F hierarchyClass x i v ↔
    ∃ α : Ordinal.{u}, i = ordinalSet α ∧ v = V α ∧ MeetsFiber MaterialMem F x (V α) ∧ ∀ β < α, ¬ MeetsFiber MaterialMem F x (V β) := by
  constructor
  · rintro ⟨hi,he,hm⟩
    obtain ⟨α,rfl,rfl⟩ := (hierarchyClass_rel _ _).1 hi
    exact ⟨α,rfl,rfl,he,fun β hβ => hm _ (ordinalSet_mem_iff.2 hβ) _ ((hierarchyClass_rel _ _).2 ⟨β,rfl,rfl⟩)⟩
  · rintro ⟨α,rfl,rfl,he,hm⟩
    refine ⟨(hierarchyClass_rel _ _).2 ⟨α,rfl,rfl⟩,he,?_⟩
    intro j hj w hw
    obtain ⟨β,rfl,rfl⟩ := (hierarchyClass_rel _ _).1 hw
    exact hm _ (ordinalSet_mem_iff.1 hj)

/-- Class choice for set witnesses with arbitrary class parameters in every material Henkin GBC expansion.
The fibers of F may be proper classes. -/
theorem material_uniformization {classes : Set (Set ZFSet.{u})} (h : Model MaterialMem classes)
    {F : Set ZFSet.{u}} (hF : F ∈ classes) : ∃ G ∈ classes, G ⊆ F ∧
      ∀ x, (∃ y, Rel MaterialMem F x y) → ∃! y, Rel MaterialMem G x y := by
  apply h.uniformize_of_firstLevel hF (hierarchyClass_mem h)
  · rintro x ⟨y,hy⟩
    let L : Set Ordinal.{u} := {α | MeetsFiber MaterialMem F x (V α)}
    have hL : Order.succ y.rank ∈ L := ⟨y,(mem_V _ _).2 (Order.lt_succ _),hy⟩
    obtain ⟨α,hα,least⟩ := wellFounded_lt.has_min L ⟨_,hL⟩
    exact ⟨ordinalSet α,V α,(firstLevel_material _ _ _).2 ⟨α,rfl,rfl,hα,fun β hβ hb => least β hb hβ⟩⟩
  · intro x i j u v hi hj
    obtain ⟨α,_,rfl,ha,hmin⟩ := (firstLevel_material _ _ _).1 hi
    obtain ⟨β,_,rfl,hb,hmin'⟩ := (firstLevel_material _ _ _).1 hj
    exact congrArg V (le_antisymm (le_of_not_gt (fun he => hmin _ he hb)) (le_of_not_gt (fun he => hmin' _ he ha)))

end Cotorsion.GBC
