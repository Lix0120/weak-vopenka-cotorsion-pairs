import WvpCpc.GBC.AdicEvaluation

namespace Cotorsion.GBC.InternalPadic
open InternalInteger InternalModule Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

variable {I : M}
def integralCode (x : M) := h.compose x (integerScalarMap N)

theorem integralCode_class : h.ClassMap (integralCode N) := h.classMap_compose h.classMap_id (h.classMap_const _)

theorem integralCode_mem (x : IntegralVector N I) : r (integralCode N x.1) (FreeModule.coefficients (coefficients N) I) := by
  obtain ⟨f,w,hw,cv⟩ := (FreeModule.mem_carrier N (InternalInteger.fields N)).1 x.2
  refine (FreeModule.mem_carrier N (fields N)).2 ⟨h.compose_function f (integerScalarMap_function N),w,hw,?_⟩
  intro i hi ne
  apply cv _ hi
  intro z
  let c : Element N := ⟨_,h.value_mem f hi⟩
  have eq : c=0 := Subtype.ext z
  apply ne
  change h.value (h.compose x.1 (integerScalarMap N)) i=_
  rw [h.compose_value f hi,integerScalarMap_val N c,eq,map_zero]
  rfl

def integral (x : IntegralVector N I) : Vector N I := ⟨_,integralCode_mem N x⟩

theorem coord_integral (x : IntegralVector N I) (i : FreeModule.Point (r:=r) I) :
    coordinate N (integral N x) i=integerHom N (coefficientInteger N (FreeModule.coeff (Coefficients.integer N) x i)) := by
  apply Subtype.ext
  exact (h.compose_value (FreeModule.isFunction N _ x.2) i.2).trans (integerScalarMap_val N (coefficientInteger N (FreeModule.coeff (Coefficients.integer N) x i)))

theorem integral_injective : Function.Injective (integral N (I:=I)) := by
  intro x y eq
  apply FreeModule.ext _ _ _
  intro i
  have e := congrArg (coordinate N · i) eq
  dsimp only at e
  rw [coord_integral,coord_integral] at e
  exact Subtype.ext (congrArg Subtype.val (integerHom_injective N e))

theorem integral_iff (x : Vector N I) :
    (∃ v : IntegralVector N I, integral N v=x) ↔ ∀ i, ∃ c : Element N, coordinate N x i=integerHom N c := by
  constructor
  · rintro ⟨v,rfl⟩ i; exact ⟨_,coord_integral N _ _⟩
  intro ex
  let f : M → M := h.value (integerScalarMap N)
  have fc : h.ClassMap f := (h.classMap_const _).apply h h.classMap_id
  obtain ⟨g,cg,inv⟩ := ModelOps.partial_inverse h fc (carrier N)
  have image (i : FreeModule.Point (r:=r) I) := ex i
  have pre (i : FreeModule.Point (r:=r) I) : r (g (h.value x.1 i.1)) (carrier N) ∧ f (g (h.value x.1 i.1))= h.value x.1 i.1 := by
    obtain ⟨c,e⟩ := image i
    exact inv _ ⟨c.1,c.2,(integerScalarMap_val N c).trans (congrArg Subtype.val e.symm)⟩
  obtain ⟨_,b,fb,bv,_⟩ := (((h.classMap_const x.1).apply h h.classMap_id).comp h cg).onSet h I
  have bf : IsFunction r I (carrier N) b := h.IsFunction_of_values fb (fun i hi => (bv i hi).symm ▸ (pre ⟨i,hi⟩).1)
  have same (i : FreeModule.Point (r:=r) I) :
      integerHom N (⟨h.value b i.1,h.value_mem bf i.2⟩ : Element N)=coordinate N x i := by
    apply Subtype.ext
    exact (integerScalarMap_val N _).symm.trans ((congrArg f (bv _ i.2)).trans (pre i).2)
  obtain ⟨_,w,hw,cv⟩ := (FreeModule.mem_carrier N (fields N)).1 x.2
  have mem : r b (FreeModule.coefficients (Coefficients.integer N) I) := by
    refine (FreeModule.mem_carrier N (InternalInteger.fields N)).2 ⟨bf,w,hw,fun i hi ne => cv _ hi ?_⟩
    intro zero
    have zx : coordinate N x ⟨i,hi⟩=0 := Subtype.ext zero
    exact ne (congrArg Subtype.val (integerHom_injective N (((same ⟨i,hi⟩).trans zx).trans (map_zero _).symm)))
  refine ⟨⟨b,mem⟩,vector_ext N (fun i => ?_)⟩
  exact (coord_integral N _ _).trans (same i)

end
end Cotorsion.GBC.InternalPadic
