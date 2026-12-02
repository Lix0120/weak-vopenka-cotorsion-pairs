import WvpCpc.GBC.AdicScalarExtension
import WvpCpc.GBC.AdicCornerEnd

namespace Cotorsion.GBC.InternalPadic.CornerData
open Wilson InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {I θ w : M} (D : CornerData N I θ w)
noncomputable section

theorem restrict_commuting (L : FreeModule.Map (Coefficients.integer N) I I)
    (T : FreeModule.Map (coefficients N) I I) (cT : FreeModule.Coded (coefficients N) T)
    (agree : ∀ x : V (N:=N) (I:=I), T (integral N x)=integral N (L x))
    (comm : ∀ x a, L (D.B.op x a)=D.B.op (L x) a) :
    ∃ f, D.End f ∧ ∀ x : Vector N I, r x.1 D.group → h.value f x.1=(T x).1 := by
  obtain ⟨t,_,et⟩ := cT
  have tmul (s : Pad N) (v : Vector N I) : T (scale N s v)=scale N s (T v) := T.map_smul _ _
  have mt (a x : V (N:=N) (I:=I)) : T (D.marker a x)=D.marker a (L x) := by
    simp only [marker,IndependentFamily.marker,map_add,tmul,agree,comm]
  have cs := ((h.classMap_const t).apply h h.classMap_id).membership h (h.classMap_const D.span)
  obtain ⟨S,ms⟩ := h.separation _ cs (vectorFields N I 0)
  have sm (v : Vector N I) : r v.1 S ↔ r (T v).1 D.span := by
    rw [ms,and_iff_right (show r v.1 (vectorFields N I 0) from v.2)]
    change r (h.value t v.1) D.span ↔ _
    rw [et]
  have cl : Closed N (I:=I) S := by
    refine ⟨fun _ hx=>(ms _).1 hx |>.1,(sm 0).2 (by rw [map_zero]; exact D.span_closed.zero_mem),?_,?_⟩
    · intro x hx y hy
      let X : Vector N I := ⟨x,((ms _).1 hx).1⟩
      let Y : Vector N I := ⟨y,((ms _).1 hy).1⟩
      exact (sm (X+Y)).2 (by rw [map_add]; exact D.span_closed.add N ((sm X).1 hx) ((sm Y).1 hy))
    · intro a ha x hx
      let X : Vector N I := ⟨x,((ms _).1 hx).1⟩
      let A : Element N := ⟨a,ha⟩
      rw [vectorFields_smul N A X]
      exact (sm _).2 (by rw [tmul]; exact D.span_closed.scale_int N A ((sm X).1 hx))
  have sub : SubsetOf r D.generators S := by
    intro z hz
    rcases D.mem_generators.1 hz with ⟨x,rfl⟩|⟨a,x,rfl⟩
    · exact (sm _).2 (by rw [agree]; exact D.generators_le_span _ (D.mem_generators.2 (Or.inl ⟨_,rfl⟩)))
    · exact (sm _).2 (by rw [mt]; exact D.generators_le_span _ (D.mem_generators.2 (Or.inr ⟨a,_,rfl⟩)))
  have action (X : Vector N I) (hx : r X.1 D.group) : r (T X).1 D.group := by
    obtain ⟨n,hn⟩ := (mem_saturation N X).1 hx
    refine (mem_saturation N _).2 ⟨n,?_⟩
    rw [← tmul]
    exact (sm _).1 (span_le cl sub _ hn)
  let f := h.restrict t D.group
  have F : IsFunction r D.group D.group f := h.restrict_function (fun z hz => by
    let X : Vector N I := ⟨z,D.group_closed.subset _ hz⟩
    exact (et X).symm ▸ action X hz)
  have fv (x : Vector N I) (hx : r x.1 D.group) : h.value f x.1=(T x).1 := (h.restrict_value _ hx).trans (et x)
  refine ⟨f,⟨F,?_,?_⟩,fv⟩
  · intro x hx y hy
    change r x D.group at hx
    change r y D.group at hy
    let X : Vector N I := ⟨x,D.group_closed.subset _ hx⟩
    let Y : Vector N I := ⟨y,D.group_closed.subset _ hy⟩
    change h.value f (h.bin (h.restrictBin _ _ _) _ _)=h.bin (h.restrictBin _ _ _) _ _
    rw [h.restrictBin_value _ hx hy,h.restrictBin_value _ (h.value_mem F hx) (h.value_mem F hy)]
    exact (fv (X+Y) (D.group_closed.add N hx hy)).trans ((congrArg Subtype.val (T.map_add X Y)).trans (congrArg₂ (h.bin (vectorFields N I 2)) (fv X hx).symm (fv Y hy).symm))
  · intro a ha x hx
    change r x D.group at hx
    change r a (carrier N) at ha
    let X : Vector N I := ⟨x,D.group_closed.subset _ hx⟩
    let A : Element N := ⟨a,ha⟩
    change h.value f (h.bin (h.restrictBin _ _ _) _ _)=h.bin (h.restrictBin _ _ _) _ _
    change h.value f (h.bin (h.restrictBin (vectorFields N I 3) (carrier N) D.group) a x)=h.bin (h.restrictBin (vectorFields N I 3) (carrier N) D.group) a (h.value f x)
    rw [h.restrictBin_value _ ha hx,h.restrictBin_value _ ha (h.value_mem F hx),vectorFields_smul N A X]
    exact (fv _ (D.group_closed.scale_int N A hx)).trans ((congrArg Subtype.val (tmul (integerHom N A) X)).trans
      ((vectorFields_smul N A (T X)).symm.trans (congrArg (h.bin (vectorFields N I 3) a) (fv X hx).symm)))

theorem extend_commuting (L : FreeModule.Map (Coefficients.integer N) I I) (cL : FreeModule.Coded (Coefficients.integer N) L)
    (comm : ∀ x a, L (D.B.op x a)=D.B.op (L x) a) :
    ∃ f, D.End f ∧ ∀ x : V (N:=N) (I:=I), h.value f (integral N x).1=(integral N (L x)).1 := by
  obtain ⟨T,cT,agree⟩ := extend_scalars cL
  obtain ⟨f,F,fv⟩ := D.restrict_commuting L T cT agree comm
  exact ⟨f,F,fun x=>(fv _ (D.integral_mem x)).trans (congrArg Subtype.val (agree x))⟩

end
end Cotorsion.GBC.InternalPadic.CornerData
