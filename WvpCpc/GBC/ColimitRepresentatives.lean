import WvpCpc.GBC.DirectedColimit

namespace Cotorsion.GBC.InternalModule.DirectFamily
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (D : DirectFamily h)
noncomputable section

private theorem memberChoiceClass : {p | r (h.second p) (h.first p)} ∈ classes := h.classMap_second.membership h h.classMap_first

def chosenMember (h : Model r classes) := (h.choiceMap (memberChoiceClass (h:=h))).choose

theorem chosenMember_class : h.ClassMap (chosenMember h) := (h.choiceMap memberChoiceClass).choose_spec.1

theorem chosenMember_mem {A : M} (ne : ∃ x, r x A) : r (chosenMember h A) A := by
  have rel (x : M) : Rel r {p | r (h.second p) (h.first p)} A x ↔ r x A := by simp [h.rel_iff]
  obtain ⟨x,hx⟩ := ne
  exact (rel _).1 ((h.choiceMap memberChoiceClass).choose_spec.2 _ ⟨_,(rel _).2 hx⟩)

abbrev repIndex (h : Model r classes) (w : M) := h.first (chosenMember h w)
abbrev repValue (h : Model r classes) (w : M) := h.second (chosenMember h w)

private def Bound (p : M) := r (h.second p) (D.index (h.first (h.first p))) ∧
  SubsetOf r (h.first (h.second (h.first p))) (h.second p) ∧ SubsetOf r (h.second (h.second (h.first p))) (h.second p)

private theorem bound_class : {p | D.Bound p} ∈ classes :=
  h.class_conj (h.classMap_second.membership h ((h.classMap_first.comp h h.classMap_first).comp h D.index_class))
    (h.class_conj (h.subset_class ((h.classMap_first.comp h h.classMap_second).comp h h.classMap_first) h.classMap_second)
      (h.subset_class ((h.classMap_first.comp h h.classMap_second).comp h h.classMap_second) h.classMap_second))

def upper (t i j : M) := (h.choiceMap D.bound_class).choose (h.opair t (h.opair i j))

theorem upper_class {t i j : M → M} (ct : h.ClassMap t) (ci : h.ClassMap i) (cj : h.ClassMap j) :
    h.ClassMap (fun x => D.upper (t x) (i x) (j x)) := (ct.pair h (ci.pair h cj)).comp h (h.choiceMap D.bound_class).choose_spec.1

variable {D} {R : RingFields M} {t : M} (G : D.Diagram R t)

include G
theorem upper_spec {i j : M} (hi : r i (D.index t)) (hj : r j (D.index t)) :
    r (D.upper t i j) (D.index t) ∧ SubsetOf r i (D.upper t i j) ∧ SubsetOf r j (D.upper t i j) := by
  let p := h.opair t (h.opair i j)
  have rel (k : M) : Rel r {a | D.Bound a} p k ↔ r k (D.index t) ∧ SubsetOf r i k ∧ SubsetOf r j k := by simp [p,Bound,h.rel_iff]
  obtain ⟨k,m⟩ := G.directed i hi j hj
  exact (rel _).1 ((h.choiceMap D.bound_class).choose_spec.2 _ ⟨k,(rel k).2 m⟩)

theorem representation {w : M} (m : r w (D.colimit t)) :
    r (repIndex h w) (D.index t) ∧ r (repValue h w) (D.obj t (repIndex h w) 0) ∧ w=D.ι t (repIndex h w) (repValue h w) := by
  obtain ⟨a,ma,e⟩ := h.mem_quotient.1 m
  have refl := (setoid G).refl _ ma
  have mem : ∃ x, r x w := ⟨a,e.symm ▸ h.mem_relationClass.2 ⟨ma,refl⟩⟩
  have sm := chosenMember_mem (h:=h) mem
  have sel : r (chosenMember h w) (h.relationClass (D.points t) (D.relation t) a) := e ▸ sm
  rw [h.mem_relationClass] at sel
  obtain ⟨i,hi,x,hx,ev⟩ := D.mem_points.1 sel.1
  have ri : repIndex h w=i := (congrArg h.first ev).trans (h.first_pair i x)
  have rv : repValue h w=x := (congrArg h.second ev).trans (h.second_pair i x)
  rw [ri,rv]
  exact ⟨hi,hx,e.trans (((h.relationClass_eq (setoid G) ma sel.1).2 sel.2).trans (congrArg (h.relationClass (D.points t) (D.relation t)) ev))⟩

theorem jointly {u v : M} (mu : r u (D.colimit t)) (mv : r v (D.colimit t)) :
    ∃ i, r i (D.index t) ∧ ∃ x, r x (D.obj t i 0) ∧ ∃ y, r y (D.obj t i 0) ∧ u=D.ι t i x ∧ v=D.ι t i y := by
  obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mu
  obtain ⟨j,hj,y,hy,rfl⟩ := D.mem_colimit.1 mv
  obtain ⟨l,hl,il,jl⟩ := G.directed i hi j hj
  exact ⟨l,hl,_,h.value_mem (G.linear _ hi _ hl il).func hx,_,h.value_mem (G.linear _ hj _ hl jl).func hy,
    (ι_map G hi hl il hx).symm,(ι_map G hj hl jl hy).symm⟩

omit G
def descend (f : M → M → M) (w : M) := f (repIndex h w) (repValue h w)

theorem descend_class {f : M → M → M} (cf : ∀ {i x : M → M}, h.ClassMap i → h.ClassMap x → h.ClassMap (fun t => f (i t) (x t))) :
    h.ClassMap (descend (h:=h) f) := cf (chosenMember_class.comp h h.classMap_first) (chosenMember_class.comp h h.classMap_second)

include G
theorem descend_ι {f : M → M → M}
    (compat : ∀ i, r i (D.index t) → ∀ j, r j (D.index t) → SubsetOf r i j → ∀ x, r x (D.obj t i 0) → f j (h.value (D.map t i j) x)=f i x)
    {i x : M} (hi : r i (D.index t)) (hx : r x (D.obj t i 0)) : descend (h:=h) f (D.ι t i x)=f i x := by
  obtain ⟨m,n,e⟩ := representation G (D.ι_mem hi hx)
  obtain ⟨j,hj,ij,kj,eq⟩ := (ι_eq_iff G hi hx m n).1 e
  exact (compat _ m _ hj kj _ n).symm.trans ((congrArg (f j) eq.symm).trans (compat i hi _ hj ij x hx))

theorem unique_desc {Y : M} {f : M → M → M} (cf : ∀ {i x : M → M}, h.ClassMap i → h.ClassMap x → h.ClassMap (fun p => f (i p) (x p)))
    (mem : ∀ i, r i (D.index t) → ∀ x, r x (D.obj t i 0) → r (f i x) Y)
    (compat : ∀ i, r i (D.index t) → ∀ j, r j (D.index t) → SubsetOf r i j → ∀ x, r x (D.obj t i 0) → f j (h.value (D.map t i j) x)=f i x) :
    ∃! g, IsFunction r (D.colimit t) Y g ∧ ∀ i, r i (D.index t) → ∀ x, r x (D.obj t i 0) → h.value g (D.ι t i x)=f i x := by
  obtain ⟨_,g,fg,ev,_⟩ := (descend_class cf).onSet h (D.colimit t)
  have fg' := h.IsFunction_of_values fg (fun w mw => by
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mw
    rw [ev _ mw,descend_ι G compat hi hx]
    exact mem i hi x hx)
  have e (i : M) (hi : r i (D.index t)) (x : M) (hx : r x (D.obj t i 0)) : h.value g (D.ι t i x)=f i x := (ev _ (D.ι_mem hi hx)).trans (descend_ι G compat hi hx)
  refine ⟨g,⟨fg',e⟩,fun p hp => h.function_ext hp.1 fg' ?_⟩
  intro w mw
  obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mw
  exact (hp.2 i hi x hx).trans (e i hi x hx).symm

end
end Cotorsion.GBC.InternalModule.DirectFamily
