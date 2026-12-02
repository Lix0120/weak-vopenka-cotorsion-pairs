import WvpCpc.GBC.GraphPresheafMaps

namespace Cotorsion.GBC.ReverseGraphSystem
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section
open scoped Classical

def underlyingMap (z : M) := if h.first z=h.emptySet then h.second z else
  if h.first (h.second z)=h.emptySet then h.second (h.second z) else h.second (h.second (h.second z))

theorem underlyingMap_class : h.ClassMap (underlyingMap h) := by
  let snd := h.classMap_second
  let snd₂ := snd.comp h snd
  exact Model.ClassMap.ite h (h.classMap_first.equalizer h (h.classMap_const _)) snd (Model.ClassMap.ite h
    ((snd.comp h h.classMap_first).equalizer h (h.classMap_const _)) snd₂ (snd₂.comp h snd))

def inSummand (z f : M) :=
  let one := h.successor h.emptySet
  if h.first z=h.emptySet then h.opair h.emptySet f else
    if h.first (h.second z)=h.emptySet then h.opair one (h.opair h.emptySet f)
    else h.opair one (h.opair one (h.opair (h.first (h.second (h.second z))) f))

private theorem nonzero : h.successor h.emptySet ≠ h.emptySet :=
  fun e => h.not_mem_empty h.emptySet ((congrArg (r h.emptySet) e).mp ((h.mem_successor _ _).2 (Or.inl rfl)))

variable {h} (T : ReverseGraphSystem h)

def targetOf (X i z : M) :=
  if h.first z=h.emptySet then T.obj i else if h.first (h.second z)=h.emptySet then completeGraph h X
  else T.obj (h.first (h.second (h.second z)))

theorem target_graph {X i U z : M} (oi : OrdinalIn r i) (m : r z (T.presheaf X i U)) : IsGraph r (T.targetOf X i z) := by
  rcases T.mem_presheaf.1 m with ⟨f,_,rfl⟩|⟨f,_,rfl⟩|⟨j,ji,f,_,rfl⟩
  · simpa [targetOf] using T.graph _ oi
  · simpa [targetOf,nonzero h] using isGraph_completeGraph h X
  · simpa [targetOf,nonzero h] using T.graph _ (Model.ordinal_mem oi ji)

theorem underlying_hom {X i U z : M} (m : r z (T.presheaf X i U)) :
    IsGraphHom r U (T.targetOf X i z) (underlyingMap h z) := by
  rcases T.mem_presheaf.1 m with ⟨f,ff,rfl⟩|⟨f,ff,rfl⟩|⟨j,_,f,ff,rfl⟩
  · simpa [targetOf,underlyingMap] using ff
  · simpa [targetOf,underlyingMap,nonzero h] using ((mem_graphInjections h).1 ff).1
  · simpa [targetOf,underlyingMap,nonzero h] using ((mem_graphInjections h).1 ff).1

theorem underlying_inj {X i U z : M} (m : r z (T.presheaf X i U)) (ne : h.first z≠h.emptySet) :
    Injection h (h.first U) (h.first (T.targetOf X i z)) (underlyingMap h z) := by
  rcases T.mem_presheaf.1 m with ⟨f,_,rfl⟩|⟨f,ff,rfl⟩|⟨j,_,f,ff,rfl⟩
  · exact (ne (h.first_pair ..)).elim
  · simpa [targetOf,underlyingMap,nonzero h] using ((mem_graphInjections h).1 ff).2
  · simpa [targetOf,underlyingMap,nonzero h] using ((mem_graphInjections h).1 ff).2

theorem inSummand_mem {X i C z H f : M} (m : r z (T.presheaf X i C)) (gf : IsGraphHom r H (T.targetOf X i z) f)
    (inj : h.first z≠h.emptySet → Injection h (h.first H) (h.first (T.targetOf X i z)) f) : r (inSummand h z f) (T.presheaf X i H) := by
  apply T.mem_presheaf.2
  rcases T.mem_presheaf.1 m with ⟨k,_,rfl⟩|⟨k,_,rfl⟩|⟨j,ji,k,_,rfl⟩
  · exact Or.inl ⟨f,by simpa [targetOf] using gf,by simp [inSummand]⟩
  · have ne := (show h.first (h.opair (h.successor h.emptySet) (h.opair h.emptySet k))≠h.emptySet by simpa using nonzero h)
    exact Or.inr (Or.inl ⟨f,(mem_graphInjections h).2 ⟨by simpa [targetOf,nonzero h] using gf,
      by simpa [targetOf,nonzero h] using inj ne⟩,by simp [inSummand,nonzero h]⟩)
  · have ne := (show h.first (h.opair (h.successor h.emptySet) (h.opair (h.successor h.emptySet) (h.opair j k)))≠h.emptySet by simpa using nonzero h)
    exact Or.inr (Or.inr ⟨j,ji,f,(mem_graphInjections h).2 ⟨by simpa [targetOf,nonzero h] using gf,
      by simpa [targetOf,nonzero h] using inj ne⟩,by simp [inSummand,nonzero h]⟩)

theorem summand_laws {X i U z : M} (m : r z (T.presheaf X i U)) :
    inSummand h z (underlyingMap h z)=z ∧ ∀ a,
      underlyingMap h (restrictElement h a z)=h.compose a (underlyingMap h z) ∧
      T.targetOf X i (restrictElement h a z)=T.targetOf X i z ∧
      h.first (restrictElement h a z)=h.first z ∧
      ∀ f, inSummand h (restrictElement h a z) f=inSummand h z f ∧
        restrictElement h a (inSummand h z f)=inSummand h z (h.compose a f) := by
  rcases T.mem_presheaf.1 m with ⟨k,_,rfl⟩|⟨k,_,rfl⟩|⟨j,_,k,_,rfl⟩ <;>
    simp [inSummand,underlyingMap,targetOf,restrictElement,nonzero h]

end
end Cotorsion.GBC.ReverseGraphSystem
