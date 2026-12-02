import WvpCpc.GBC.WilsonCylinder

namespace Cotorsion.GBC.Wilson.PowerHom
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {X Y C D f : M} (q : PowerHom h N X Y C D f)
noncomputable section

private def ContainsCylinder (N : NaturalNumbers h) (X Y f T : M) : Prop := ∃ n, r n N.set ∧
  ∃ b, IsFunction r n Y b ∧ ∃ A, r A (fiber (h:=h) (X:=X) (f:=f) n b) ∧
    ∀ a, IsFunction r Y X a → r (h.compose b a) A → r a T

private theorem cylinderFilter_exists (N : NaturalNumbers h) (X Y f : M) : ∃ F, ∀ T,
    r T F ↔ SubsetOf r T (h.functions Y X) ∧ ContainsCylinder N X Y f T := by
  let v := Expr.var (A := ℕ)
  let func (i t g : ℕ) := AlgebraFormula.function (k:=0) |>.call [v i,v t,v g]
  let test : SetFormula 0 := .allIn 14 (v 5) (.allIn 15 (v 12) ((SetFormula.allIn 16 (v 10)
    (.eq (.app (v 15) (v 16)) (.app (v 14) (.app (v 11) (v 16))))).imp (.mem (v 14) (v 0))))
  let p : SetFormula 0 := .exIn 10 (v 1) (.ex 11 (.conj (func 10 3 11) (.ex 12 (.conj
    (.allIn 13 (v 12) (func 10 2 13)) (.conj (.mem (v 11) (.app (v 4) (v 12))) test)))))
  let σ (i : ℕ) : Expr (Fin 6) := .var (Fin.ofNat' 6 i)
  obtain ⟨F,mem⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i)
    ![N.set,X,Y,f,h.functions Y X] (h.powerSet (h.functions Y X))
  refine ⟨F,fun T => (mem T).trans ?_⟩
  rw [SetFormula.realize_compile h,h.mem_powerSet]
  apply and_congr_right
  intro _
  simp only [p,test,func,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.interpret_call,
    GraphFormula.interpret_function,SetTerm.interpret,Function.update,v,σ]
  change (∃ n, r n N.set ∧ ∃ b, IsFunction r n Y b ∧ ∃ A, (∀ t, r t A → IsFunction r n X t) ∧ r b (h.value f A) ∧
    ∀ a, r a (h.functions Y X) → ∀ t, r t A → (∀ i, r i n → h.value t i = h.value a (h.value b i)) → r a T) ↔ _
  constructor
  · rintro ⟨n,hn,b,fb,A,typ,am,ev⟩
    refine ⟨n,hn,b,fb,A,mem_fiber.2 ⟨fun t ht => h.mem_functions.2 (typ t ht),am⟩,?_⟩
    exact fun a fa hm => ev a (h.mem_functions.2 fa) _ hm (fun _ hi => h.compose_value fb hi)
  · rintro ⟨n,hn,b,fb,A,la,ev⟩
    obtain ⟨al,am⟩ := mem_fiber.1 la
    refine ⟨n,hn,b,fb,A,fun t ht => h.mem_functions.1 (al t ht),am,?_⟩
    intro a ha t ht eqn
    have fa := h.mem_functions.1 ha
    have e := h.function_ext (h.mem_functions.1 (al t ht)) (h.compose_function fb fa)
      (fun i hi => (eqn i hi).trans (h.compose_value fb hi).symm)
    exact ev _ fa (e ▸ ht)

private def cylinderFilter (N : NaturalNumbers h) (X Y f : M) := (cylinderFilter_exists N X Y f).choose
private theorem mem_cylinderFilter {T : M} : r T (cylinderFilter N X Y f) ↔ SubsetOf r T (h.functions Y X) ∧ ContainsCylinder N X Y f T :=
  (cylinderFilter_exists N X Y f).choose_spec T

private theorem compose_pull {m k i b d a S : M} (ib : IsFunction r m Y b) (id₀ : IsFunction r k Y d)
    (ii : IsFunction r m k i) (ai : IsFunction r Y X a) (di : ∀ j, r j m → h.value d (h.value i j) = h.value b j)
    (hs : r (h.compose d a) (Word.pull h X k i S)) : r (h.compose b a) S := by
  have eqn := h.function_ext (h.compose_function ii (h.compose_function id₀ ai)) (h.compose_function ib ai) (fun j hj => by
    rw [h.compose_value ii hj,h.compose_value id₀ (h.value_mem ii hj),di _ hj,h.compose_value ib hj])
  exact eqn ▸ ((Word.mem_pull h).1 hs).2

include q in
private theorem cylinder_filter : FilterOn h (h.functions Y X) (cylinderFilter N X Y f) := by
  refine ⟨fun _ hz => (mem_cylinderFilter.1 hz).1,mem_cylinderFilter.2 ⟨fun _ hz => hz,?_⟩,?_,?_,?_⟩
  · have b := h.IsFunction_of_values (h.identity_function h.emptySet) (fun x hx => (h.not_mem_empty x hx).elim (C := r (h.value (h.identity h.emptySet) x) Y))
    exact ⟨_,N.zero,_,b,_,(q.fiber_ultra N.zero b).univ,fun _ fa _ => h.mem_functions.2 fa⟩
  · intro empty
    obtain ⟨_,n,hn,b,fb,A,la,inside⟩ := mem_cylinderFilter.1 empty
    obtain ⟨a,fa,ha⟩ := q.cylinder_nonempty hn fb la
    exact h.not_mem_empty a (inside a fa ha)
  · intro S hs T st ti
    obtain ⟨_,n,hn,b,fb,A,la,inside⟩ := mem_cylinderFilter.1 hs
    exact mem_cylinderFilter.2 ⟨ti,n,hn,b,fb,A,la,fun a fa ha => st a (inside a fa ha)⟩
  · intro S hs T ht
    obtain ⟨si,n,hn,b,fb,A,la,as⟩ := mem_cylinderFilter.1 hs
    obtain ⟨_,m,hm,c,fc,B,lb,bt⟩ := mem_cylinderFilter.1 ht
    obtain ⟨k,hk,nk,d,fd,pr,j,fj,dj⟩ := N.combine hn fb hm fc
    let i := h.identity n
    have fi : IsFunction r n k i := h.IsFunction_of_values (h.identity_function n) (fun x hx => by change r (h.value (h.identity n) x) k; rw [h.identity_value hx]; exact nk x hx)
    have di (t : M) (ht : r t n) : h.value d (h.value i t) = h.value b t := by rw [show h.value i t = t from h.identity_value ht]; exact pr _ ht
    have ei := h.function_ext (h.compose_function fi fd) fb (fun t ht => (h.compose_value fi ht).trans (di t ht))
    have ej := h.function_ext (h.compose_function fj fd) fc (fun t ht => (h.compose_value fj ht).trans (dj t ht))
    have il := (q.fiber_coherence hk hn fd fi (mem_fiber.1 la).1).2 (by rwa [ei])
    have jl := (q.fiber_coherence hk hm fd fj (mem_fiber.1 lb).1).2 (by rwa [ej])
    refine mem_cylinderFilter.2 ⟨fun _ hz => si _ (h.mem_interSet.1 hz).1,k,hk,d,fd,_,(q.fiber_ultra hk fd).inter _ il _ jl,?_⟩
    intro a fa hst
    obtain ⟨ia,ja⟩ := h.mem_interSet.1 hst
    exact h.mem_interSet.2 ⟨as _ fa (compose_pull fb fd fi fa di ia),bt _ fa (compose_pull fc fd fj fa dj ja)⟩

include q in
/-- An ultrafilter on assignments with the prescribed coordinate ultrafilters. -/
theorem assignment_ultrafilter : ∃ U, UltraOn h (h.functions Y X) U ∧
    ∀ n, r n N.set → ∀ b, IsFunction r n Y b → ∀ A, SubsetOf r A (h.functions n X) →
      (r (Word.pull h X Y b A) U ↔ r A (fiber (h:=h) (X:=X) (f:=f) n b)) := by
  obtain ⟨U,u,incl⟩ := (cylinder_filter q).exists_ultra
  have lift {n b A : M} (hn : r n N.set) (fb : IsFunction r n Y b) (la : r A (fiber (h:=h) (X:=X) (f:=f) n b)) :
      r (Word.pull h X Y b A) U := by
    apply incl
    apply mem_cylinderFilter.2
    exact ⟨fun _ hz => h.mem_functions.2 ((Word.mem_pull h).1 hz).1,n,hn,b,fb,A,la,fun _ fa ha => (Word.mem_pull h).2 ⟨fa,ha⟩⟩
  refine ⟨U,u,fun n hn b fb A sa => ⟨?_,lift hn fb⟩⟩
  intro la
  rcases (q.fiber_ultra hn fb).decide A sa with am | neg
  · exact am
  · obtain ⟨a,ha⟩ := u.nonempty (u.inter _ la _ (lift hn fb neg))
    obtain ⟨pos,nl⟩ := h.mem_interSet.1 ha
    exact ((h.mem_diffSet.1 ((Word.mem_pull h).1 nl).2).2 ((Word.mem_pull h).1 pos).2).elim

end
end Cotorsion.GBC.Wilson.PowerHom
