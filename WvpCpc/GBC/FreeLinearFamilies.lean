import WvpCpc.GBC.BilinearExtension

namespace Cotorsion.GBC.InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (k : Coefficients h)
noncomputable section

def liftFamily (I J : M → M) {v : M → M} (cv : h.ClassMap v) (t : M) :=
  lift k (I t) (fields k (J t)) (h.table v cv t (I t))

theorem liftFamily_class {I J v : M → M} (ci : h.ClassMap I) (cj : h.ClassMap J) (cv : h.ClassMap v) : h.ClassMap (liftFamily k I J cv) :=
  lift_class k ci (fun n => cj.comp h (fields_class k n)) (cv.table_params h h.classMap_id ci)

theorem liftFamily_spec {I J v : M → M} (cv : h.ClassMap v) {t : M}
    (ok : ∀ a, r a (I t) → r (v (h.opair t a)) (coefficients k (J t))) :
    Linear h k.carrier (fields k (I t)) (fields k (J t)) (liftFamily k I J cv t) ∧
    ∀ a, r a (I t) → h.value (liftFamily k I J cv t) (basis k (I t) a)=v (h.opair t a) := by
  obtain ⟨_,ft,ev⟩ := h.table_function cv t (I t)
  have f := h.IsFunction_of_values ft (fun x hx => (ev x hx).symm ▸ ok x hx)
  have L := lift_spec k (module k (J t)) f
  exact ⟨L.1,fun x hx => (L.2 x hx).trans (ev x hx)⟩

def subValue (I x y : M) := h.bin (add k I) x (h.bin (smul k I) (-1 : k.Element).1 y)

theorem subValue_class {I x y : M → M} (cI : h.ClassMap I) (cx : h.ClassMap x) (cy : h.ClassMap y) :
    h.ClassMap (fun p => subValue k (I p) (x p) (y p)) :=
  ((cI.comp h (add_class k)).apply h cx).apply h (((cI.comp h (smul_class k)).apply h (h.classMap_const _)).apply h cy)

theorem subValue_eq {I : M} (v w : Vector k I) : subValue k I v.1 w.1 = (v-w).1 := by rw [sub_eq_add_neg];rfl

theorem Coded.sub {I J : M} {F G : Map k I J} (cf : Coded k F) (cg : Coded k G) : Coded k (F-G) := by
  obtain ⟨f,cF,eF⟩ := cf.on_class k
  obtain ⟨g,cG,eG⟩ := cg.on_class k
  apply Coded.of_class k _ (subValue_class k (h.classMap_const _) cF cG)
  intro x
  rw [eF x,eG x,subValue_eq]
  rfl

end
end Cotorsion.GBC.InternalModule.FreeModule
