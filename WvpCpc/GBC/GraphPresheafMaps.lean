import WvpCpc.GBC.GraphPresheaf

namespace Cotorsion.GBC.ReverseGraphSystem
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
open scoped Classical

def restrictElement (a z : M) :=
  let one := h.successor h.emptySet
  let wrap := h.opair one
  if h.first z = h.emptySet then h.opair h.emptySet (h.compose a (h.second z))
  else if h.first (h.second z) = h.emptySet then wrap (h.opair h.emptySet (h.compose a (h.second (h.second z))))
  else wrap (wrap (h.opair (h.first (h.second (h.second z))) (h.compose a (h.second (h.second (h.second z))))))

private theorem one_ne_zero : h.successor h.emptySet ≠ h.emptySet :=
  fun e => h.not_mem_empty _ (e ▸ (h.mem_successor _ _).2 (Or.inl rfl))

theorem restrictElement_class {a z : M → M} (ca : h.ClassMap a) (cz : h.ClassMap z) :
    h.ClassMap (fun x => restrictElement h (a x) (z x)) := by
  let snd := cz.comp h h.classMap_second
  let snd₂ := snd.comp h h.classMap_second
  let c₀ := h.classMap_const h.emptySet
  let c₁ := h.classMap_const (h.successor h.emptySet)
  apply Model.ClassMap.ite h ((cz.comp h h.classMap_first).equalizer h c₀)
    (c₀.pair h (h.classMap_compose ca snd))
  apply Model.ClassMap.ite h ((snd.comp h h.classMap_first).equalizer h c₀)
    (c₁.pair h (c₀.pair h (h.classMap_compose ca snd₂)))
    (c₁.pair h (c₁.pair h ((snd₂.comp h h.classMap_first).pair h (h.classMap_compose ca (snd₂.comp h h.classMap_second)))))

variable {h} (T : ReverseGraphSystem h)

theorem restrictElement_mem {X i C D a z : M} (oi : OrdinalIn r i) (gc : IsGraph r C)
    (arrow : r a (graphInjections h C D)) (mem : r z (T.presheaf X i D)) :
    r (restrictElement h a z) (T.presheaf X i C) := by
  apply T.mem_presheaf.2
  rcases T.mem_presheaf.1 mem with ⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩ | ⟨j,ji,f,hf,rfl⟩
  · exact Or.inl ⟨_,IsGraphHom.comp (h := h) gc (T.graph i oi) ((mem_graphInjections h).1 arrow).1 hf,by simp [restrictElement]⟩
  · exact Or.inr (Or.inl ⟨_,graphInjection_comp h gc (isGraph_completeGraph h X) arrow hf,by simp [restrictElement,one_ne_zero]⟩)
  · exact Or.inr (Or.inr ⟨j,ji,_,graphInjection_comp h gc (T.graph _ (Model.ordinal_mem oi ji)) arrow hf,by simp [restrictElement,one_ne_zero]⟩)

private theorem id_comp {U V f : M} (hf : IsFunction r U V f) : h.compose (h.identity U) f = f := by
  apply h.function_ext (h.compose_function (h.identity_function U) hf) hf
  intro x hx
  rw [h.compose_value (h.identity_function U) hx,h.identity_value hx]

private theorem assoc {U V W Z f g k : M} (hf : IsFunction r U V f) (hg : IsFunction r V W g) (hk : IsFunction r W Z k) :
    h.compose f (h.compose g k) = h.compose (h.compose f g) k := by
  apply h.function_ext (h.compose_function hf (h.compose_function hg hk)) (h.compose_function (h.compose_function hf hg) hk)
  intro x hx
  rw [h.compose_value hf hx,h.compose_value hg (h.value_mem hf hx),h.compose_value (h.compose_function hf hg) hx,h.compose_value hf hx]

theorem restrictElement_id {X i C z : M} (hz : r z (T.presheaf X i C)) :
    restrictElement h (h.identity (h.first C)) z = z := by
  rcases T.mem_presheaf.1 hz with ⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩ | ⟨j,_,f,hf,rfl⟩
  · simp [restrictElement,id_comp (hf.values (h := h)).1]
  · simp [restrictElement,one_ne_zero,id_comp ((mem_graphInjections h).1 hf).2.func]
  · simp [restrictElement,one_ne_zero,id_comp ((mem_graphInjections h).1 hf).2.func]

theorem restrictElement_comp {X i B C D a b z : M} (fa : IsFunction r (h.first B) (h.first C) a)
    (fb : IsFunction r (h.first C) (h.first D) b) (hz : r z (T.presheaf X i D)) :
    restrictElement h a (restrictElement h b z) = restrictElement h (h.compose a b) z := by
  rcases T.mem_presheaf.1 hz with ⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩ | ⟨j,_,f,hf,rfl⟩
  · simp [restrictElement,assoc fa fb (hf.values (h := h)).1]
  · simp [restrictElement,one_ne_zero,assoc fa fb ((mem_graphInjections h).1 hf).2.func]
  · simp [restrictElement,one_ne_zero,assoc fa fb ((mem_graphInjections h).1 hf).2.func]

end
end Cotorsion.GBC.ReverseGraphSystem
