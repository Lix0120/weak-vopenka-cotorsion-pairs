import WvpCpc.GBC.CoherentEndMaps
import WvpCpc.GBC.CoherentRegular

namespace Cotorsion.GBC.InternalModule.CoherentEnd
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G X : Fields M}

structure FreeSummand (h : Model r classes) (R : RingFields M) (G : Fields M) where
  incl : M
  proj : M
  incl_linear : Linear h (R 0) (rightRegular h R) G incl
  proj_linear : Linear h (R 0) G (rightRegular h R) proj
  split : h.compose incl proj=h.identity (R 0)

namespace FreeSummand
variable (D : FreeSummand h R G) (A : RightModule h R G) (rr : RingAxioms h R)
theorem proj_incl {a : M} (ma : r a (R 0)) : h.value D.proj (h.value D.incl a)=a :=
  (h.compose_value D.incl_linear.func ma).symm.trans ((congrArg (h.value · a) D.split).trans (h.identity_value ma))

def fromElement (X : Fields M) (x : M) := h.table _ (((h.classMap_const (X 3)).apply h ((h.classMap_const D.proj).apply h h.classMap_second)).apply h h.classMap_first) x (G 0)
theorem from_class (X : Fields M) : h.ClassMap (D.fromElement X) :=
  (((h.classMap_const (X 3)).apply h ((h.classMap_const D.proj).apply h h.classMap_second)).apply h h.classMap_first).table h (h.classMap_const _)
theorem from_value {x y : M} (my : r y (G 0)) : h.value (D.fromElement X x) y=h.bin (X 3) (h.value D.proj y) x := by
  simp only [fromElement,h.table_val _ _ _ _ my,h.first_pair,h.second_pair,Model.bin]

include A rr in
theorem from_linear (B : RightModule h R X) {x : M} (mx : r x (X 0)) : Linear h (R 0) G X (D.fromElement X x) := by
  obtain ⟨k,⟨L,ev⟩,_⟩ := rightRegular_hom h rr B mx
  have U := Linear.compose h A D.proj_linear L
  obtain ⟨_,t,_⟩ := h.table_function (((h.classMap_const (X 3)).apply h ((h.classMap_const D.proj).apply h h.classMap_second)).apply h h.classMap_first) x (G 0)
  have ff : IsFunction r (G 0) (X 0) (D.fromElement X x) := h.IsFunction_of_values t (fun y my=> (D.from_value my).symm ▸ h.bin_mem B.smul_func (h.value_mem D.proj_linear.func my) mx)
  have eq := h.function_ext U.func ff (fun y my => (h.compose_value D.proj_linear.func my).trans
    ((rightRegular_hom_value h rr L (h.value_mem D.proj_linear.func my)).trans ((congrArg (h.bin (X 3) _) ev).trans (D.from_value my).symm)))
  exact eq ▸ U

def vector := h.value D.incl (R 2)
include rr in
theorem vector_mem : r D.vector (G 0) := h.value_mem D.incl_linear.func rr.one_mem
def e := D.fromElement G D.vector
def scalar (s : M) := D.fromElement G (h.value D.incl s)
theorem scalar_class : h.ClassMap D.scalar := ((h.classMap_const D.incl).apply h h.classMap_id).comp h (D.from_class _)
include A rr in
theorem scalar_mem {s : M} (ms : r s (R 0)) : r (D.scalar s) (endSet (h:=h) R G) :=
  mem_homs.2 (D.from_linear A rr A (h.value_mem D.incl_linear.func ms))
include A rr in
theorem e_mem : r D.e (endSet (h:=h) R G) := D.scalar_mem A rr rr.one_mem

include rr in
theorem from_at_vector (B : RightModule h R X) {x : M} (mx : r x (X 0)) : h.value (D.fromElement X x) D.vector=x :=
  (D.from_value (D.vector_mem rr)).trans ((congrArg (fun s=>h.bin (X 3) s x) (D.proj_incl rr.one_mem)).trans (B.one_smul x mx))

include A rr in
theorem from_add (B : RightModule h R X) {x y : M} (mx : r x (X 0)) (my : r y (X 0)) :
    D.fromElement X (h.bin (X 2) x y)=h.bin (phi (h:=h) R G X 2) (D.fromElement X x) (D.fromElement X y) := by
  have F := D.from_linear A rr B mx
  have K := D.from_linear A rr B my
  apply Eq.trans _ (addition_eq (mem_homs.2 F) (mem_homs.2 K)).symm
  apply h.function_ext (D.from_linear A rr B (h.bin_mem B.add_func mx my)).func (sumMap_func B.add_func F.func K.func)
  intro v mv
  rw [D.from_value mv,sumMap_value _ mv,D.from_value mv,D.from_value mv,B.smul_add _ (h.value_mem D.proj_linear.func mv) _ mx _ my]

include A rr in
theorem from_zero (B : RightModule h R X) : D.fromElement X (X 1)=phi (h:=h) R G X 1 :=
  h.function_ext (D.from_linear A rr B B.zero_mem).func (zero_linear h A B).func (fun _ mv => (D.from_value mv).trans ((B.smul_zero _ (h.value_mem D.proj_linear.func mv)).trans (constantMap_value h _ mv).symm))

include A rr in
theorem compose_from {f x : M} (B : RightModule h R X) (F : Linear h (R 0) G X f) (mx : r x (G 0)) :
    h.compose (D.fromElement G x) f=D.fromElement X (h.value f x) := by
  have T := D.from_linear A rr A mx
  apply h.function_ext (h.compose_function T.func F.func) (D.from_linear A rr B (h.value_mem F.func mx)).func
  exact fun _ mv => (h.compose_value T.func mv).trans ((congrArg (h.value f) (D.from_value mv)).trans
    ((F.map_smul _ (h.value_mem D.proj_linear.func mv) _ mx).trans (D.from_value mv).symm))

include A rr in
theorem compose_scalar (B : RightModule h R X) {x s : M} (mx : r x (X 0)) (ms : r s (R 0)) :
    h.compose (D.scalar s) (D.fromElement X x)=D.fromElement X (h.bin (X 3) s x) := by
  have E := D.compose_from A rr B (D.from_linear A rr B mx) (h.value_mem D.incl_linear.func ms)
  apply E.trans (congrArg (D.fromElement X) ?_)
  exact (D.from_value (h.value_mem D.incl_linear.func ms)).trans (congrArg (fun t=>h.bin (X 3) t x) (D.proj_incl ms))

include A rr in
theorem scalar_add {a b : M} (ma : r a (R 0)) (mb : r b (R 0)) :
    D.scalar (h.bin (R 3) a b)=h.bin (ring (h:=h) R G 3) (D.scalar a) (D.scalar b) :=
  (congrArg (D.fromElement G) (D.incl_linear.map_add _ ma _ mb)).trans (D.from_add A rr A (h.value_mem D.incl_linear.func ma) (h.value_mem D.incl_linear.func mb))

include A rr in
theorem scalar_mul {a b : M} (ma : r a (R 0)) (mb : r b (R 0)) :
    D.scalar (h.bin (R 4) a b)=h.bin (ring (h:=h) R G 4) (D.scalar a) (D.scalar b) := by
  have e := D.incl_linear.map_smul b mb a ma
  rw [rightRegular_mul h mb ma] at e
  exact (congrArg (D.fromElement G) e).trans ((D.compose_scalar A rr A (h.value_mem D.incl_linear.func ma) mb).symm.trans
    (multiplication_eq (D.scalar_mem A rr ma) (D.scalar_mem A rr mb)).symm)

include A rr in
theorem scalar_zero : D.scalar (R 1)=ring (h:=h) R G 1 :=
  (congrArg (D.fromElement G) (D.incl_linear.map_zero h (rightRegular_module h rr) A)).trans (D.from_zero A rr A)

end FreeSummand
end
end Cotorsion.GBC.InternalModule.CoherentEnd
