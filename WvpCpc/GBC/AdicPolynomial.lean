import WvpCpc.GBC.AdicIndependentFamily
import WvpCpc.GBC.WordCardinality

namespace Cotorsion.GBC.InternalPadic.Polynomial
open Wilson InverseSystem.Material InternalInteger InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section
open Classical

private def readCoeff (w n : M) := if r (h.value w n) (completion N) then h.value w n else (0 : Pad N).1
private theorem read_class {w n : M → M} (cw : h.ClassMap w) (cn : h.ClassMap n) : h.ClassMap (fun p => readCoeff N (w p) (n p)) :=
  let c := cw.apply h cn
  Model.ClassMap.ite h (c.membership h (h.classMap_const _)) c (h.classMap_const _)
private theorem read_mem (w n : M) : r (readCoeff N w n) (completion N) := by
  dsimp only [readCoeff]
  split_ifs with m
  · exact m
  · exact (0 : Pad N).2
private def op (p : M) :=
  let w := h.first (h.first p)
  let x := h.second (h.first p)
  let n := h.first (h.second p)
  let a := h.second (h.second p)
  h.opair (h.successor n) (h.bin (addition N) (h.bin (multiplication N) a x) (readCoeff N w n))
private theorem op_class : h.ClassMap (op N) :=
  let n := h.classMap_second.comp h h.classMap_first
  let a := h.classMap_second.comp h h.classMap_second
  let w := h.classMap_first.comp h h.classMap_first
  let x := h.classMap_first.comp h h.classMap_second
  (n.comp h h.classMap_successor).pair h (((h.classMap_const _).apply h (((h.classMap_const _).apply h a).apply h x)).apply h (read_class N w n))

private def inputs := h.product (N.words (completion N)) (completion N)
private def states := h.product N.set (completion N)
private theorem table_exists : ∃ t, IsFunction r N.set (h.functions (inputs N) (states N)) t ∧
    (∀ u, r u (inputs N) → h.bin t h.emptySet u=h.opair h.emptySet (0 : Pad N).1) ∧
    ∀ n, r n N.set → ∀ u, r u (inputs N) → h.bin t (h.successor n) u=op N (h.opair u (h.bin t n u)) := by
  let z := h.opair h.emptySet (0 : Pad N).1
  obtain ⟨_,b,fb,ev,_⟩ := (h.classMap_const z).onSet h (inputs N)
  have start : r z (states N) := h.pair_mem_product.2 ⟨N.zero,(0 : Pad N).2⟩
  have fbase := h.IsFunction_of_values fb (fun x hx => ev _ hx ▸ start)
  obtain ⟨t,ft,ez,es⟩ := N.recursion_with_parameter fbase (op_class N) (fun u hu p hp => by
    obtain ⟨w,hw,x,hx,rfl⟩ := h.mem_product.1 hu
    obtain ⟨n,hn,a,ha,rfl⟩ := h.mem_product.1 hp
    simp only [op,h.first_pair,h.second_pair]
    exact h.pair_mem_product.2 ⟨N.succ hn,h.bin_mem (addition_function N) (h.bin_mem (multiplication_function N) ha hx) (read_mem N _ _)⟩)
  exact ⟨t,ft,fun u hu => (ez u hu).trans (ev u hu),es⟩

private def table := (table_exists N).choose
private def state (w x n : M) := h.bin (table N) n (h.opair w x)
private theorem state_class {w x n : M → M} (cw : h.ClassMap w) (cx : h.ClassMap x) (cn : h.ClassMap n) :
    h.ClassMap (fun i => state N (w i) (x i) (n i)) :=
  ((h.classMap_const _).apply h cn).apply h (cw.pair h cx)
private theorem zero {w x : M} (hw : r w (N.words (completion N))) (hx : r x (completion N)) :
    state N w x h.emptySet=h.opair h.emptySet (0 : Pad N).1 :=
  (table_exists N).choose_spec.2.1 _ (h.pair_mem_product.2 ⟨hw,hx⟩)
private theorem succ {w x n : M} (hw : r w (N.words (completion N))) (hx : r x (completion N)) (hn : r n N.set) :
    state N w x (h.successor n)=h.opair (h.successor (h.first (state N w x n)))
    (h.bin (addition N) (h.bin (multiplication N) (h.second (state N w x n)) x) (readCoeff N w (h.first (state N w x n)))) := by
  simpa only [state,table,op,h.first_pair,h.second_pair] using (table_exists N).choose_spec.2.2 n hn _ (h.pair_mem_product.2 ⟨hw,hx⟩)

private theorem index {w x : M} (hw : r w (N.words (completion N))) (hx : r x (completion N)) :
    ∀ n, r n N.set → h.first (state N w x n)=n := by
  apply N.induction_eq ((state_class N (h.classMap_const _) (h.classMap_const _) h.classMap_id).comp h h.classMap_first) h.classMap_id
  · exact (congrArg h.first (zero N hw hx)).trans (h.first_pair _ _)
  · intro n hn ih
    change h.first (state N w x n)=n at ih
    exact (congrArg h.first (succ N hw hx hn)).trans ((h.first_pair _ _).trans (congrArg h.successor ih))

def eval (w x n : M) := h.second (state N w x n)
theorem eval_class {w x n : M → M} (cw : h.ClassMap w) (cx : h.ClassMap x) (cn : h.ClassMap n) :
    h.ClassMap (fun i => eval N (w i) (x i) (n i)) := (state_class N cw cx cn).comp h h.classMap_second

theorem eval_mem {w x n : M} (hw : r w (N.words (completion N))) (hx : r x (completion N)) (hn : r n N.set) :
    r (eval N w x n) (completion N) := by
  have m : r (state N w x n) (states N) := h.bin_mem (table_exists N).choose_spec.1 hn (h.pair_mem_product.2 ⟨hw,hx⟩)
  obtain ⟨_,_,a,ha,eq⟩ := h.mem_product.1 m
  simpa only [eval,eq,h.second_pair] using ha

def value {w : M} (hw : r w (N.words (completion N))) (x : Pad N) (n : N.Element) : Pad N :=
  ⟨eval N w x.1 n.1,eval_mem N hw x.2 n.2⟩

theorem value_zero {w : M} (hw : r w (N.words (completion N))) (x : Pad N) : value N hw x 0=0 :=
  Subtype.ext ((congrArg h.second (zero N hw x.2)).trans (h.second_pair _ _))

def coefficient (w : M) (n : N.Element) : Pad N := ⟨readCoeff N w n.1,read_mem N _ _⟩
theorem value_succ {w : M} (hw : r w (N.words (completion N))) (x : Pad N) (n : N.Element) :
    value N hw x (n+1) = value N hw x n*x+coefficient N w n := by
  apply Subtype.ext
  change eval N w x.1 (n+1).1=_
  rw [N.succ_val n,eval,succ N hw x.2 n.2,h.second_pair,index N hw x.2 n.1 n.2]
  rfl

theorem value_one {w : M} (hw : r w (N.words (completion N))) (x : Pad N) : value N hw x 1=coefficient N w 0 := by
  simpa [value_zero] using value_succ N hw x 0

theorem at_coeff {w D : M} (fw : IsFunction r D (completion N) w) (n : N.Element) (hn : r n.1 D) :
    (coefficient N w n).1 = h.value w n.1 := by
  exact if_pos (h.value_mem fw hn)

/-- The coded set of roots of the polynomial with coefficients in w, in descending degree. -/
def roots (w : M) := h.classSection
  ((eval_class N h.classMap_first h.classMap_second (h.classMap_first.comp h h.classMap_domain)).equalizer h (h.classMap_const (0 : Pad N).1))
  w (completion N)

theorem roots_class : h.ClassMap (roots N) := h.classMap_classSection _ h.classMap_id (h.classMap_const _)
theorem mem_roots {w x : M} : r x (roots N w) ↔ r x (completion N) ∧ eval N w x (h.domain w)=(0 : Pad N).1 := by
  simp [roots,h.mem_classSection]

end
end Cotorsion.GBC.InternalPadic.Polynomial
