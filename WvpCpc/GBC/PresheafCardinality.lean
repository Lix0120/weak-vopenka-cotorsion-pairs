import WvpCpc.GBC.PresheafModule
import WvpCpc.GBC.FreeModuleInjections

namespace Cotorsion.GBC.BoundedGraph.Presheaf
open Wilson InternalModule InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

/-- The vertex set of H injects into the basis of M(H) by maps out of a one-vertex graph. -/
theorem vertices_in_basis {I S H : M} (hI : ∃ x, r x I) (sub : SubsetOf r S (objects h I))
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃ C, r C S ∧ Isomorphic h G C)
    (gH : IsGraph r H) : ∃ f, Injection h (h.first H) ((injections (h := h) H gH).basis S) f := by
  obtain ⟨a,ha⟩ := hI
  let U := h.upair a a
  let G := h.opair U h.emptySet
  have ua : r a U := h.mem_upair.2 (Or.inl rfl)
  have only {x : M} (hx : r x U) : x = a := (h.mem_upair.1 hx).elim (fun e => e) (fun e => e)
  have gG : IsGraph r G := ⟨U,h.emptySet,h.ordered_iff.2 rfl,fun z hz => (h.not_mem_empty z hz).elim⟩
  have uf : Injection h (h.first G) I (h.identity U) := by
    rw [show h.first G=U from h.first_pair _ _]
    exact ⟨h.IsFunction_of_values (h.identity_function U) (fun x hx => (h.identity_value hx).symm ▸ (only hx).symm ▸ ha),
      fun _ hx _ hy _ => (only hx).trans (only hy).symm⟩
  obtain ⟨C,hC,p,q,fp,fq,_,right⟩ := reps G gG ⟨_,uf⟩
  have u (x : M) (hx : r x (h.first C)) : h.value q x = a :=
    only (by simpa only [G,h.first_pair] using h.value_mem (fq.values (h := h)).1 hx)
  let b := h.value p a
  have cb : r b (h.first C) := h.value_mem (fp.values (h := h)).1 (by simpa only [G,h.first_pair] using ua)
  have one (x : M) (hx : r x (h.first C)) : x = b := (right x hx).symm.trans (congrArg (h.value p) (u x hx))
  let j (y : M) := h.table h.first h.classMap_first y (h.first C)
  have cj : h.ClassMap j := Model.ClassMap.table_params h h.classMap_first h.classMap_id (h.classMap_const _)
  have val (y x : M) (hx : r x (h.first C)) : h.value (j y) x = y := by
    simp only [j,h.table_val _ _ _ _ hx,h.first_pair]
  have inj {y : M} (hy : r y (h.first H)) : r (j y) (graphInjections h C H) := by
    obtain ⟨_,fj,_⟩ := h.table_function h.classMap_first y (h.first C)
    have ff : IsFunction r (h.first C) (h.first H) (j y) := h.IsFunction_of_values fj (fun x hx => (val y x hx).symm ▸ hy)
    apply (mem_graphInjections h).2
    refine ⟨IsGraphHom.of_values ((mem_objects h).1 (sub _ hC)).2 gH ff ?_,ff,fun x hx z hz _ => (one x hx).trans (one z hz).symm⟩
    intro x z ed hx hz
    have no := h.graphEntry_iff.1 ((fq.values (h := h)).2 _ _ ed hx hz)
    rw [show h.second G = h.emptySet from h.second_pair _ _] at no
    exact (h.not_mem_empty _ no).elim
  let t := (h.classMap_const C).pair h cj
  obtain ⟨_,f,ff,ev,_⟩ := t.onSet h (h.first H)
  have mem (y : M) (hy : r y (h.first H)) := ((injections (h := h) H gH).mem_basis (S := S)).2 ⟨C,hC,j y,inj hy,rfl⟩
  refine ⟨f,h.IsFunction_of_values ff (fun y hy => (ev y hy).symm ▸ mem y hy),?_⟩
  intro y hy z hz e
  have d := (h.opair_inj ((ev y hy).symm.trans (e.trans (ev z hz)))).2
  exact (val y b cb).symm.trans ((congrArg (fun f => h.value f b) d).trans (val z b cb))

/-- |H| ≤ |M(H)| inside the GBC model. -/
theorem vertices_in_module (N : NaturalNumbers h) {I S H : M} (hI : ∃ x, r x I) (sub : SubsetOf r S (objects h I))
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃ C, r C S ∧ Isomorphic h G C)
    (gH : IsGraph r H) : ∃ f, Injection h (h.first H) ((linearization N (injections (h := h) H gH) I S).fields 0) f := by
  let B := (injections (h := h) H gH).basis S
  let k := TwoElementRing.coefficients N
  obtain ⟨f,F⟩ := vertices_in_basis hI sub reps gH
  let t := FreeModule.basisTable k B
  have ft := FreeModule.basisTable_function k B
  refine ⟨h.compose f t,h.compose_function F.func ft,?_⟩
  intro x hx y hy e
  have px := h.value_mem F.func hx
  have py := h.value_mem F.func hy
  rw [h.compose_value F.func hx,h.compose_value F.func hy,FreeModule.basisTable_val k px,FreeModule.basisTable_val k py] at e
  exact F.inj x hx y hy (FreeModule.basis_inj k (TwoElementRing.zero_ne_one h).symm px e)

/-- The cardinals of the modules Mᵦ are unbounded in the model. -/
theorem unbounded_modules (N : NaturalNumbers h) {I S : M} (hI : ∃ x, r x I) (sub : SubsetOf r S (objects h I))
    (reps : ∀ G, IsGraph r G → (∃ f, Injection h (h.first G) I f) → ∃ C, r C S ∧ Isomorphic h G C)
    (T : ReverseGraphSystem h) (B : M) :
    ∃ i, ∃ oi : OrdinalIn r i, ∀ f, ¬ Injection h ((linearization N (injections _ (T.graph i oi)) I S).fields 0) B f := by
  obtain ⟨b,_,bd⟩ := T.size_bound
  have oi := (bd B).1
  refine ⟨b B,oi,fun f ff => ?_⟩
  obtain ⟨p,pp⟩ := vertices_in_module N hI sub reps (T.graph (b B) oi)
  apply (bd B).2 _ oi (Or.inr rfl) (h.compose p f)
  refine ⟨h.compose_function pp.func ff.func,?_⟩
  intro x hx y hy e
  rw [h.compose_value pp.func hx,h.compose_value pp.func hy] at e
  exact pp.inj x hx y hy (ff.inj _ (h.value_mem pp.func hx) _ (h.value_mem pp.func hy) e)

end
end Cotorsion.GBC.BoundedGraph.Presheaf
