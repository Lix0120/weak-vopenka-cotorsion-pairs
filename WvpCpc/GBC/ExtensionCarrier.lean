import WvpCpc.GBC.EssentialQuotient

namespace Cotorsion.GBC.Model
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)

noncomputable def extensionCarrier (X W : M) := h.unionPair X (h.product W (h.powerSet W))

private theorem fresh_subset {E W f : M} (ff : IsFunction r E W f)
    (inj : ∀ x, r x E → ∀ y, r y E → h.value f x = h.value f y → x = y) :
    ∃ D, SubsetOf r D W ∧ ∀ x, r x E → h.second x ≠ D := by
  obtain ⟨_,s,_,ev,_⟩ := h.classMap_second.onSet h E
  let v := Expr.var (A := ℕ)
  let p : SetFormula 0 := (.exIn 10 (v 1) ((.eq (.app (v 2) (v 10)) (v 0) : SetFormula 0).conj
    (.mem (v 0) (.app (v 3) (v 10)))) : SetFormula 0).imp .falsum
  let σ (i : ℕ) : Expr (Fin 4) := .var (Fin.ofNat' 4 i)
  obtain ⟨D,mem⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![E,f,s] W
  have d (w : M) : r w D ↔ r w W ∧ ¬ ∃ x, r x E ∧ h.value f x = w ∧ r w (h.value s x) := by
    rw [mem,SetFormula.realize_compile]
    rfl
  refine ⟨D,fun w hw => ((d _).1 hw).1,fun x hx e => ?_⟩
  let w := h.value f x
  have sd : h.value s x = D := (ev x hx).trans e
  have no : ¬ r w D := fun hw => ((d _).1 hw).2 ⟨x,hx,rfl,sd ▸ hw⟩
  exact no ((d w).2 ⟨h.value_mem ff hx,by
    rintro ⟨y,hy,eqn,hm⟩
    obtain rfl := inj y hy x hx eqn
    exact no (sd ▸ hm)⟩)

/-- For the embedding i : E → T, there is an embedding g of T into the fixed carrier with g(i(x)) = x for x ∈ E. -/
theorem extend_embedding {X W E T i t : M} (sub : SubsetOf r E (h.extensionCarrier X W))
    (fi : IsFunction r E T i) (ft : IsFunction r T W t)
    (ii : ∀ x, r x E → ∀ y, r y E → h.value i x = h.value i y → x = y)
    (it : ∀ x, r x T → ∀ y, r y T → h.value t x = h.value t y → x = y) :
    ∃ B g, SubsetOf r B (h.extensionCarrier X W) ∧ IsFunction r T B g ∧
      (∀ b, r b B → ∃ y, r y T ∧ h.value g y = b) ∧
      (∀ x, r x T → ∀ y, r y T → h.value g x = h.value g y → x = y) ∧
      ∀ x, r x E → h.value g (h.value i x) = x := by
  classical
  have f := h.compose_function fi ft
  obtain ⟨D,ds,fresh⟩ := h.fresh_subset f (fun x hx y hy eqn => ii x hx y hy
    (it _ (h.value_mem fi hx) _ (h.value_mem fi hy) ((h.compose_value fi hx).symm.trans (eqn.trans (h.compose_value fi hy)))))
  let I := h.image i E
  obtain ⟨_,s,_,ev⟩ := h.equation_table (h.classMap_const E) ((h.classMap_const i).apply h h.classMap_second)
    h.classMap_first I (fun x hx => by simpa using h.mem_image.1 hx)
  have sv {x : M} (hx : r x I) : r (h.value s x) E ∧ h.value i (h.value s x) = x := by simpa using ev _ hx
  let S := {x | r x I}
  have sc : S ∈ classes := h.comprehension (Elementary.mem (k := 0) (n := 2) 0 1) Fin.elim0 (fun i => Fin.elim0 i) ![I]
  let F (x : M) := if r x I then h.value s x else h.opair (h.value t x) D
  have fc : h.ClassMap F := ClassMap.ite h sc ((h.classMap_const s).apply h h.classMap_id)
    (((h.classMap_const t).apply h h.classMap_id).pair h (h.classMap_const D))
  obtain ⟨B,g,fg,eg,ran⟩ := fc.onSet h T
  have newval {x : M} (nx : ¬ r x I) : F x = h.opair (h.value t x) D := if_neg nx
  have oldval {x : M} (ex : r x I) : F x = h.value s x := if_pos ex
  have dis {x y : M} (ex : r x I) (ny : ¬ r y I) (eqn : F x = F y) : False := by
    rw [oldval ex,newval ny] at eqn
    exact fresh _ (sv ex).1 (by simpa using congrArg h.second eqn)
  refine ⟨B,g,?_,fg,?_,?_,?_⟩
  · intro b hb
    obtain ⟨y,hy,rfl⟩ := (ran _).1 hb
    by_cases ey : r y I
    · exact oldval ey ▸ sub _ (sv ey).1
    · exact newval ey ▸ h.mem_unionPair.2 (Or.inr (h.mem_product.2
        ⟨_,h.value_mem ft hy,D,(h.mem_powerSet _ _).2 ds,rfl⟩))
  · intro b hb
    obtain ⟨y,hy,rfl⟩ := (ran _).1 hb
    exact ⟨_,hy,eg _ hy⟩
  · intro x hx y hy eqn
    have eq' := (eg _ hx).symm.trans (eqn.trans (eg _ hy))
    by_cases ex : r x I <;> by_cases ey : r y I
    · rw [oldval ex,oldval ey] at eq'
      exact (sv ex).2.symm.trans ((congrArg (h.value i) eq').trans (sv ey).2)
    · exact (dis ex ey eq').elim
    · exact (dis ey ex eq'.symm).elim
    · rw [newval ex,newval ey] at eq'
      exact it _ hx _ hy (h.opair_inj eq').1
  · intro x hx
    have ix : r (h.value i x) I := h.mem_image.2 ⟨x,hx,rfl⟩
    exact (eg _ (h.value_mem fi hx)).trans ((oldval ix).trans (ii _ (sv ix).1 _ hx (sv ix).2))

end Cotorsion.GBC.Model
