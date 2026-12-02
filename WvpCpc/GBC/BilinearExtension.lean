import WvpCpc.GBC.CodedLinearMaps
import WvpCpc.GBC.FreeModuleFunctor

namespace Cotorsion.GBC.InternalModule.FreeModule
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : Coefficients h)
noncomputable section

/-- Simultaneous extension of internal functions on a basis. -/
structure LinearExtension (I J : M) where
  extend : M → M
  definable : h.ClassMap extend
  linear : ∀ f, IsFunction r I (coefficients N J) f → Linear h ((N.fields) 0) (fields N I) (fields N J) (extend f)
  basis : ∀ f, IsFunction r I (coefficients N J) f → ∀ i, r i I → h.value (extend f) (FreeModule.basis N I i)=h.value f i

def linearExtension (I J : M) : LinearExtension N I J where
  extend := lift N I (fields N J)
  definable := lift_class N (X:=fun _ => fields N J) (h.classMap_const I) (fun _ => h.classMap_const _) h.classMap_id
  linear _ f := (lift_spec N (module N J) f).1
  basis _ f := (lift_spec N (module N J) f).2

structure Bilinear (I J K : M) where
  op : Vector N I →ₗ[N.Element] Map N J K
  table : M
  func : IsFunction r (coefficients N I) (h.functions (coefficients N J) (coefficients N K)) table
  value : ∀ a : Vector N I, ∀ b : Vector N J, h.bin table a.1 b.1=(op a b).1

namespace Bilinear
variable {N} {I J K : M} (B : Bilinear N I J K)

theorem left (y : Vector N J) : Coded N (B.op.flip y) := by
  apply Coded.of_class N _ (((h.classMap_const B.table).apply h h.classMap_id).apply h (h.classMap_const y.1))
  exact fun x => B.value x y

theorem right (x : Vector N I) : Coded N (B.op x) :=
  Coded.of_class N _ ((h.classMap_const (h.value B.table x.1)).apply h h.classMap_id) (B.value x)

variable (N)
private theorem of_basis_aux (L : LinearExtension N I K) (R : LinearExtension N J K) {f : M → M} (cf : h.ClassMap f)
    (mem : ∀ i, r i I → ∀ j, r j J → r (f (h.opair i j)) (coefficients N K)) :
    ∃ B : Bilinear N I J K, ∀ i : Point (r:=r) I, ∀ j : Point (r:=r) J, (B.op (basisVector N i) (basisVector N j)).1=f (h.opair i.1 j.1) := by
  let g i := h.table f cf i J
  have cg : h.ClassMap g := cf.table h (h.classMap_const J)
  have fg (i : M) (hi : r i I) : IsFunction r J (coefficients N K) (g i) := by
    obtain ⟨_,t,ev⟩ := h.table_function cf i J
    exact h.IsFunction_of_values t (fun j hj => ev j hj ▸ mem i hi j hj)
  let b i := R.extend (g i)
  have cb : h.ClassMap b := cg.comp h R.definable
  let action (i : Point (r:=r) I) : Map N J K := mapOfCode N (R.linear (g i.1) (fg i.1 i.2))
  let at' (t : M) := h.value (b (h.second t)) (h.first t)
  have c' : h.ClassMap at' := (h.classMap_second.comp h cb).apply h h.classMap_first
  let v y := h.table at' c' y I
  have cv : h.ClassMap v := c'.table h (h.classMap_const I)
  have ev (y : Vector N J) (i : Point (r:=r) I) : h.value (v y.1) i.1=(action i y).1 := by
    change h.value (h.table at' c' y.1 I) i.1=h.value (b i.1) y.1
    simp only [h.table_val _ _ _ _ i.2,at',h.first_pair,h.second_pair]
  have fv (y : Vector N J) : IsFunction r I (coefficients N K) (v y.1) := by
    obtain ⟨_,t,_⟩ := h.table_function c' y.1 I
    exact h.IsFunction_of_values t (fun i hi => ev y ⟨i,hi⟩ ▸ (action ⟨i,hi⟩ y).2)
  let m (y : Vector N J) : Map N I K := mapOfCode N (L.linear _ (fv y))
  have cm (y : Vector N J) : Coded N (m y) := coded_mapOfCode N _
  have emb (y : Vector N J) (i : Point (r:=r) I) : m y (basisVector N i)=action i y :=
    Subtype.ext ((L.basis _ (fv y) _ i.2).trans (ev y i))
  let F : Vector N J →ₗ[N.Element] Map N I K := {
    toFun := m
    map_add' := fun x y => (cm _).ext N ((cm x).add N (cm y)) (fun i => (emb (x+y) i).trans <|
      ((action i).map_add x y).trans (congrArg₂ (· + ·) (emb x i).symm (emb y i).symm))
    map_smul' := fun a y => (cm _).ext N ((cm y).smul N a) (fun i => (emb (a • y) i).trans <|
      ((action i).map_smul a y).trans (congrArg (a • ·) (emb y i).symm)) }
  let mul (p : M) := h.value (L.extend (v (h.second p))) (h.first p)
  have c : h.ClassMap mul := ((h.classMap_second.comp h cv).comp h L.definable).apply h h.classMap_first
  have mul_val (a : Vector N I) (b : Vector N J) : mul (h.opair a.1 b.1)=(F b a).1 := by simp [mul,F,m,mapOfCode]
  obtain ⟨t,ft,val⟩ := c.curry (X:=coefficients N I) (Y:=coefficients N J) (Z:=coefficients N K)
    (fun a ha b hb => mul_val ⟨a,ha⟩ ⟨b,hb⟩ ▸ (F ⟨b,hb⟩ ⟨a,ha⟩).2)
  refine ⟨⟨F.flip,t,ft,fun a b => (val _ a.2 _ b.2).trans (mul_val a b)⟩,fun i j => ?_⟩
  exact (congrArg Subtype.val (emb (basisVector N j) i)).trans ((R.basis _ (fg _ i.2) _ j.2).trans (h.table_val _ _ _ _ j.2))

theorem of_basis {f : M → M} (cf : h.ClassMap f)
    (mem : ∀ i, r i I → ∀ j, r j J → r (f (h.opair i j)) (coefficients N K)) :
    ∃ B : Bilinear N I J K, ∀ i : Point (r:=r) I, ∀ j : Point (r:=r) J,
      (B.op (basisVector N i) (basisVector N j)).1=f (h.opair i.1 j.1) :=
  of_basis_aux N (linearExtension N I K) (linearExtension N J K) cf mem

theorem associative_of_basis (B : Bilinear N I I I) (assoc : ∀ i j k : Point (r:=r) I,
    B.op (B.op (basisVector N i) (basisVector N j)) (basisVector N k)=B.op (basisVector N i) (B.op (basisVector N j) (basisVector N k))) :
    ∀ x y z : Vector N I, B.op (B.op x y) z=B.op x (B.op y z) := by
  intro x y z
  apply LinearMap.congr_fun (((B.left z).comp N (B.left y)).ext N (B.left (B.op y z)) ?_) x
  intro i
  let a := basisVector N i
  apply LinearMap.congr_fun (((B.left z).comp N (B.right a)).ext N ((B.right a).comp N (B.left z)) ?_) y
  intro j
  let b := basisVector N j
  apply LinearMap.congr_fun ((B.right (B.op a b)).ext N ((B.right a).comp N (B.right b)) ?_) z
  exact assoc i j

end Bilinear
end
end Cotorsion.GBC.InternalModule.FreeModule
