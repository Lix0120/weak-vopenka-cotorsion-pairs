import WvpCpc.GBC.FreeModuleSpan

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

abbrev Map (I J : M) := Vector N I →ₗ[N.Element] Vector N J

def Coded {I J : M} (L : Map N I J) := ∃ f, Linear h ((N.fields) 0) (fields N I) (fields N J) f ∧
  ∀ x : Vector N I, h.value f x.1=(L x).1

def mapOfCode {I J f : M} (hf : Linear h ((N.fields) 0) (fields N I) (fields N J) f) : Map N I J where
  toFun x := ⟨h.value f x.1,h.value_mem hf.func x.2⟩
  map_add' x y := Subtype.ext (hf.map_add _ x.2 _ y.2)
  map_smul' s x := Subtype.ext (hf.map_smul _ s.2 _ x.2)

theorem coded_mapOfCode {I J f : M} (hf : Linear h ((N.fields) 0) (fields N I) (fields N J) f) :
    Coded N (mapOfCode N hf) := ⟨f,hf,fun _ => rfl⟩

theorem Coded.of_class {I J : M} (L : Map N I J) {a : M → M} (ca : h.ClassMap a) (ev : ∀ x : Vector N I, a x.1=(L x).1) : Coded N L := by
  obtain ⟨_,f,ff,val,_⟩ := ca.onSet h (coefficients N I)
  have fv (x : Vector N I) := (val _ x.2).trans (ev x)
  refine ⟨f,⟨h.IsFunction_of_values ff (fun x hx => fv ⟨x,hx⟩ ▸ (L ⟨x,hx⟩).2),?_,?_⟩,fv⟩
  · intro x hx y hy
    let a : Vector N I := ⟨x,hx⟩
    let b : Vector N I := ⟨y,hy⟩
    exact (fv (a+b)).trans ((congrArg Subtype.val (L.map_add a b)).trans (congrArg₂ (h.bin (add N J)) (fv a).symm (fv b).symm))
  · intro s hs x hx
    let a : N.Element := ⟨s,hs⟩
    let b : Vector N I := ⟨x,hx⟩
    exact (fv (a • b)).trans ((congrArg Subtype.val (L.map_smul a b)).trans (congrArg (h.bin (smul N J) s) (fv b).symm))

theorem Coded.on_class {I J : M} {L : Map N I J} (c : Coded N L) :
    ∃ a : M → M, h.ClassMap a ∧ ∀ x : Vector N I, a x.1=(L x).1 := by
  obtain ⟨f,_,ev⟩ := c
  exact ⟨h.value f,(h.classMap_const f).apply h h.classMap_id,ev⟩

theorem Coded.add {I J : M} {L K : Map N I J} (cL : Coded N L) (cK : Coded N K) : Coded N (L+K) := by
  obtain ⟨f,cf,ef⟩ := cL.on_class N
  obtain ⟨g,cg,eg⟩ := cK.on_class N
  apply Coded.of_class N _ (((h.classMap_const (FreeModule.add N J)).apply h cf).apply h cg)
  exact fun x => congrArg₂ (h.bin (FreeModule.add N J)) (ef x) (eg x)

theorem Coded.smul {I J : M} {L : Map N I J} (cL : Coded N L) (s : N.Element) : Coded N (s • L) := by
  obtain ⟨f,cf,ef⟩ := cL.on_class N
  apply Coded.of_class N _ (((h.classMap_const (FreeModule.smul N J)).apply h (h.classMap_const s.1)).apply h cf)
  exact fun x => congrArg (h.bin (FreeModule.smul N J) s.1) (ef x)

theorem Coded.comp {I J K : M} {F : Map N I J} {G : Map N J K} (cG : Coded N G) (cF : Coded N F) : Coded N (G.comp F) := by
  obtain ⟨f,cf,ef⟩ := cF.on_class N
  obtain ⟨g,cg,eg⟩ := cG.on_class N
  exact Coded.of_class N _ (cf.comp h cg) (fun x => (congrArg g (ef x)).trans (eg (F x)))

theorem Coded.ext {I J : M} {L K : Map N I J} (cL : Coded N L) (cK : Coded N K)
    (e : ∀ i : Point (r:=r) I, L (basisVector N i)=K (basisVector N i)) : L=K := by
  obtain ⟨f,F,ef⟩ := cL
  obtain ⟨g,G,eg⟩ := cK
  apply LinearMap.ext
  intro x
  exact Subtype.ext ((ef x).symm.trans ((linear_eq_of_support N (module N J) F G x (fun i _ => (ef _).trans ((congrArg Subtype.val (e i)).trans (eg _).symm))).trans (eg x)))

theorem coded_id (I : M) : Coded N (LinearMap.id : Map N I I) := Coded.of_class N _ h.classMap_id (fun _ => rfl)

end
end Cotorsion.GBC.InternalModule.FreeModule
