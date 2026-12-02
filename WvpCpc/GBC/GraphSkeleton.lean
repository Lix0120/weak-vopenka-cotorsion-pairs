import WvpCpc.GBC.CountableGraphCategory
import WvpCpc.GBC.GraphInjections

namespace Cotorsion.GBC.BoundedGraph
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

def Isomorphic (X Y : M) :=
  ∃ f g, IsGraphHom r X Y f ∧ IsGraphHom r Y X g ∧
    (∀ x, r x (h.first X) → h.value g (h.value f x) = x) ∧
    (∀ y, r y (h.first Y) → h.value f (h.value g y) = y)

private theorem iso_class : {z | Isomorphic h (h.first z) (h.second z)} ∈ classes := by
  let v := Expr.var (A := ℕ)
  let back (U f g : ℕ) : SetFormula 0 :=
    .allIn 6 (v U) (.eq (.app (v g) (.app (v f) (v 6))) (v 6))
  let φ : SetFormula 0 := .ex 4 (.ex 5 (.conj (GraphFormula.hom.call [v 0,v 1,v 4])
    (.conj (GraphFormula.hom.call [v 1,v 0,v 5]) (.conj (back 2 4 5) (back 3 5 4)))))
  let a : Fin 4 → M → M := ![h.first,h.second,h.first ∘ h.first,h.first ∘ h.second]
  have ca : ∀ i, h.ClassMap (a i) := by
    intro i
    fin_cases i <;> first | exact h.classMap_first | exact h.classMap_second
                          | exact h.classMap_first.comp h h.classMap_first
                          | exact h.classMap_second.comp h h.classMap_first
  have C := h.formula_class φ (K := Fin.elim0) (fun i => i.elim0) a ca
  convert C using 1
  ext z
  simp [Isomorphic,φ,back,v,a,SetFormula.interpret,SetFormula.allIn,SetFormula.interpret_call,SetTerm.interpret,Function.update]

theorem Isomorphic.refl {X : M} (gx : IsGraph r X) : Isomorphic h X X :=
  ⟨_,_,IsGraphHom.id X gx,IsGraphHom.id X gx,
    fun x hx => by rw [h.identity_value hx,h.identity_value hx],
    fun x hx => by rw [h.identity_value hx,h.identity_value hx]⟩

theorem Isomorphic.symm {X Y : M} : Isomorphic h X Y → Isomorphic h Y X :=
  fun ⟨f,g,hf,hg,l,r'⟩ => ⟨g,f,hg,hf,r',l⟩

theorem Isomorphic.trans {X Y Z : M} (gx : IsGraph r X) (gz : IsGraph r Z)
    (xy : Isomorphic h X Y) (yz : Isomorphic h Y Z) : Isomorphic h X Z := by
  obtain ⟨f,g,hf,hg,l,r'⟩ := xy
  obtain ⟨p,q,hp,hq,l',r''⟩ := yz
  have F := (hf.values (h := h)).1
  have G := (hg.values (h := h)).1
  have P := (hp.values (h := h)).1
  have Q := (hq.values (h := h)).1
  refine ⟨h.compose f p,h.compose q g,IsGraphHom.comp gx gz hf hp,IsGraphHom.comp gz gx hq hg,?_,?_⟩
  · intro x hx
    rw [h.compose_value F hx,h.compose_value Q (h.value_mem P (h.value_mem F hx)),l' _ (h.value_mem F hx),l _ hx]
  · intro z hz
    rw [h.compose_value Q hz,h.compose_value F (h.value_mem G (h.value_mem Q hz)),r' _ (h.value_mem Q hz),r'' _ hz]

/-- The set of representatives for the graphs of cardinality at most |I| in §2,
with the complete graph on I as the representative of its isomorphism class. -/
theorem skeleton (I : M) : ∃ S, SubsetOf r S (objects h I) ∧ r (completeGraph h I) S ∧
    ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) →
      ∃! K, r K S ∧ Isomorphic h G K := by
  classical
  let U := objects h I
  let B := completeGraph h I
  have bU : r B U := (mem_objects h).2 ⟨h.pair_mem_product.2
    ⟨(h.mem_powerSet _ _).2 (fun _ v => v),(h.mem_powerSet _ _).2 (fun _ v => v)⟩,isGraph_completeGraph h I⟩
  obtain ⟨E,e⟩ := h.separation _ (iso_class h) (h.product U U)
  have rel {x y : M} (hx : r x U) (hy : r y U) : r (h.opair x y) E ↔ Isomorphic h x y := by
    simpa only [h.pair_mem_product,hx,hy,true_and,Set.mem_setOf_eq,h.first_pair,h.second_pair] using e (h.opair x y)
  have s : h.SetoidOn U E := ⟨fun x hx => (rel hx hx).2 (Isomorphic.refl h ((mem_objects h).1 hx).2),
    fun _ hx _ hy d => (rel hy hx).2 (Isomorphic.symm h ((rel hx hy).1 d)),
    fun _ hx _ hy _ hz a b => (rel hx hz).2 (Isomorphic.trans h ((mem_objects h).1 hx).2 ((mem_objects h).1 hz).2
      ((rel hx hy).1 a) ((rel hy hz).1 b))⟩
  let D : Set M := {p | r (h.second p) (h.first p)}
  have cD : D ∈ classes := h.classMap_second.membership h h.classMap_first
  obtain ⟨pick,cp,good⟩ := h.choiceMap cD
  have rd (x y : M) : Rel r D x y ↔ r y x := by simp only [h.rel_iff,D,Set.mem_setOf_eq,h.first_pair,h.second_pair]
  let V := h.relationClass U E
  let rep (t : M) := if t = V B then B else pick t
  have cr : h.ClassMap rep := Model.ClassMap.ite h (h.classMap_id.equalizer h (h.classMap_const (V B))) (h.classMap_const B) cp
  have entry (x : M) (hx : r x U) : r (rep (V x)) (V x) := by
    have m : r x (V x) := h.mem_relationClass.2 ⟨hx,s.refl x hx⟩
    by_cases d : V x = V B
    · rw [d]
      simpa [rep] using (h.mem_relationClass.2 ⟨bU,s.refl B bU⟩ : r B (V B))
    · simpa only [rep,if_neg d] using (rd _ _).1 (good _ ⟨_,(rd _ _).2 m⟩)
  let S := h.classImage cr (h.quotient U E)
  have mem {y : M} : r y S ↔ ∃ x, r x U ∧ rep (V x) = y := by
    rw [h.mem_classImage]
    exact ⟨fun ⟨t,ht,d⟩ => by obtain ⟨x,hx,rfl⟩ := h.mem_quotient.1 ht; exact ⟨x,hx,d⟩,
      fun ⟨x,hx,d⟩ => ⟨V x,h.mem_quotient.2 ⟨x,hx,rfl⟩,d⟩⟩
  refine ⟨S,?_,mem.2 ⟨B,bU,by simp [rep,B]⟩,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem.1 hy
    exact (h.mem_relationClass.1 (entry x hx)).1
  · rintro G gg ⟨f,hf⟩
    obtain ⟨X,xI,gx,f,g,hf,hg,l,r'⟩ := graph_on_subset h gg hf
    have xU : r X U := (mem_objects h).2 ⟨xI,gx⟩
    have gx' : Isomorphic h G X := ⟨f,g,hf,hg,l,r'⟩
    have ⟨rx,xr⟩ := h.mem_relationClass.1 (entry X xU)
    refine ⟨rep (V X),⟨mem.2 ⟨X,xU,rfl⟩,Isomorphic.trans h gg ((mem_objects h).1 rx).2 gx' ((rel xU rx).1 xr)⟩,?_⟩
    rintro Y ⟨hy,gY⟩
    obtain ⟨Z,hz,rfl⟩ := mem.1 hy
    have ⟨rz,zr⟩ := h.mem_relationClass.1 (entry Z hz)
    have YX := Isomorphic.trans h ((mem_objects h).1 rz).2 gx (Isomorphic.symm h gY) gx'
    have ZX := Isomorphic.trans h ((mem_objects h).1 hz).2 gx ((rel hz rz).1 zr) YX
    exact congrArg rep ((h.relationClass_eq s hz xU).2 ((rel hz xU).2 ZX))

end
end Cotorsion.GBC.BoundedGraph
