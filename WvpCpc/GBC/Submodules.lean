import WvpCpc.GBC.Homomorphisms

namespace Cotorsion.GBC
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

namespace Model
variable (h)
private def evalPair (p : M) := h.value (h.first p) (h.second p)
private theorem classMap_evalPair : h.ClassMap h.evalPair := Model.ClassMap.apply h h.classMap_first h.classMap_second

def restrict (f A : M) := h.table h.evalPair h.classMap_evalPair f A

theorem restrict_value {A x : M} (f : M) (hx : r x A) : h.value (h.restrict f A) x = h.value f x := by
  simp [restrict,h.table_val _ _ _ _ hx,evalPair]

theorem restrict_function {A B f : M} (mem : ∀ x, r x A → r (h.value f x) B) : IsFunction r A B (h.restrict f A) := by
  obtain ⟨_,ht,_⟩ := h.table_function h.classMap_evalPair f A
  exact h.IsFunction_of_values ht (fun x hx => by rw [h.restrict_value _ hx]; exact mem x hx)

theorem classMap_restrict {f A : M → M} (hf : h.ClassMap f) (hA : h.ClassMap A) : h.ClassMap (fun p => h.restrict (f p) (A p)) := by
  let V (p : M) := h.value (h.first (h.first p)) (h.second p)
  have hV : h.ClassMap V := Model.ClassMap.apply h (h.classMap_first.comp h h.classMap_first) h.classMap_second
  have hm := (hf.pair h hA).comp h (Model.ClassMap.table h hV h.classMap_second)
  have ee (p : M) : h.table V hV (h.opair (f p) (A p)) (h.second (h.opair (f p) (A p))) = h.restrict (f p) (A p) := by
    rw [h.second_pair]
    apply h.extensional
    intro z
    simp [restrict,h.mem_table,V,evalPair]
  have e : (fun q => h.table V hV q (h.second q)) ∘ (fun p => h.opair (f p) (A p)) = fun p => h.restrict (f p) (A p) := funext ee
  exact e ▸ hm

private def row (p : M) := h.restrict (h.value (h.first (h.first p)) (h.second p)) (h.second (h.first p))

private theorem classMap_row : h.ClassMap h.row :=
  h.classMap_restrict (Model.ClassMap.apply h (h.classMap_first.comp h h.classMap_first) h.classMap_second) (h.classMap_first.comp h h.classMap_second)

def restrictBin (o A B : M) := h.table h.row h.classMap_row (h.opair o B) A

theorem restrictBin_row (o B : M) {A x : M} (hx : r x A) : h.value (h.restrictBin o A B) x = h.restrict (h.value o x) B := by
  simp [restrictBin,h.table_val _ _ _ _ hx,row]

theorem restrictBin_value (o : M) {A B x y : M} (hx : r x A) (hy : r y B) : h.bin (h.restrictBin o A B) x y = h.bin o x y := by
  rw [bin,h.restrictBin_row _ _ hx,h.restrict_value _ hy,bin]

theorem restrictBin_function {A B C o : M} (mem : ∀ x, r x A → ∀ y, r y B → r (h.bin o x y) C) :
    IsFunction r A (h.functions B C) (h.restrictBin o A B) := by
  obtain ⟨_,ht,_⟩ := h.table_function h.classMap_row (h.opair o B) A
  apply h.IsFunction_of_values ht
  intro x hx
  change r (h.value (h.restrictBin o A B) x) _
  rw [h.restrictBin_row _ _ hx,h.mem_functions]
  exact h.restrict_function (mem x hx)

end Model

namespace InternalModule
variable {R : RingFields M} {X Y : Fields M}

structure Closed (S : M) (R : RingFields M) (X : Fields M) : Prop where
  subset : SubsetOf r S (X 0)
  zero_mem : r (X 1) S
  add_mem : ∀ x, r x S → ∀ y, r y S → r (h.bin (X 2) x y) S
  smul_mem : ∀ a, r a (R 0) → ∀ x, r x S → r (h.bin (X 3) a x) S

def submodule (h : Model r classes) (R : RingFields M) (X : Fields M) (S : M) : Fields M :=
  ![S,X 1,h.restrictBin (X 2) S S,h.restrictBin (X 3) (R 0) S]

theorem Closed.module {S : M} (cl : Closed (h:=h) S R X) (ring : RingAxioms h R) (src : RightModule h R X) :
    RightModule h R (submodule h R X S) := by
  let add := h.restrictBin (X 2) S S
  let smul := h.restrictBin (X 3) (R 0) S
  have fA : IsFunction r S (h.functions S S) add := h.restrictBin_function cl.add_mem
  have fS : IsFunction r (R 0) (h.functions S S) smul := h.restrictBin_function cl.smul_mem
  have ea (x y : M) (hx : r x S) (hy : r y S) : h.bin add x y = h.bin (X 2) x y := h.restrictBin_value _ hx hy
  have es (a x : M) (ha : r a (R 0)) (hx : r x S) : h.bin smul a x = h.bin (X 3) a x := h.restrictBin_value _ ha hx
  change RightModule h R ![S,X 1,add,smul]
  refine ⟨⟨cl.zero_mem,fA,?_,?_,?_,?_⟩,fS,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy z hz
    change h.bin add (h.bin add x y) z = h.bin add x (h.bin add y z)
    rw [ea _ _ (h.bin_mem fA hx hy) hz,ea _ _ hx (h.bin_mem fA hy hz),ea _ _ hx hy,ea _ _ hy hz]
    exact src.assoc _ (cl.subset _ hx) _ (cl.subset _ hy) _ (cl.subset _ hz)
  · intro x hx
    exact (ea _ _ cl.zero_mem hx).trans (src.zero_add _ (cl.subset _ hx))
  · intro x hx
    obtain ⟨a,ha,eq⟩ := ring.inverse (R 2) ring.one_mem
    refine ⟨h.bin (X 3) a x,cl.smul_mem _ ha _ hx,(ea _ _ (cl.smul_mem _ ha _ hx) hx).trans ?_⟩
    have e := src.add_smul a ha (R 2) ring.one_mem x (cl.subset _ hx)
    rw [eq,src.zero_smul _ (cl.subset _ hx),src.one_smul _ (cl.subset _ hx)] at e
    exact e.symm
  · intro x hx y hy
    exact (ea _ _ hx hy).trans ((src.comm _ (cl.subset _ hx) _ (cl.subset _ hy)).trans (ea _ _ hy hx).symm)
  · intro x hx
    exact (es _ _ ring.one_mem hx).trans (src.one_smul _ (cl.subset _ hx))
  · intro a ha b hb x hx
    change h.bin smul (h.bin (R 4) b a) x = h.bin smul a (h.bin smul b x)
    rw [es _ _ (h.bin_mem ring.mul_func hb ha) hx,es _ _ ha (h.bin_mem fS hb hx),es _ _ hb hx]
    exact src.mul_smul _ ha _ hb _ (cl.subset _ hx)
  · intro a ha x hx y hy
    change h.bin smul a (h.bin add x y) = h.bin add (h.bin smul a x) (h.bin smul a y)
    rw [es _ _ ha (h.bin_mem fA hx hy),ea _ _ hx hy,ea _ _ (h.bin_mem fS ha hx) (h.bin_mem fS ha hy),es _ _ ha hx,es _ _ ha hy]
    exact src.smul_add _ ha _ (cl.subset _ hx) _ (cl.subset _ hy)
  · intro a ha
    exact (es _ _ ha cl.zero_mem).trans (src.smul_zero _ ha)
  · intro a ha b hb x hx
    change h.bin smul (h.bin (R 3) a b) x = h.bin add (h.bin smul a x) (h.bin smul b x)
    rw [es _ _ (h.bin_mem ring.add_func ha hb) hx,ea _ _ (h.bin_mem fS ha hx) (h.bin_mem fS hb hx),es _ _ ha hx,es _ _ hb hx]
    exact src.add_smul _ ha _ hb _ (cl.subset _ hx)
  · intro x hx
    exact (es _ _ ring.zero_mem hx).trans (src.zero_smul _ (cl.subset _ hx))

theorem Closed.inclusion {S : M} (cl : Closed (h:=h) S R X) : Linear h (R 0) (submodule h R X S) X (h.identity S) := by
  refine ⟨Model.IsFunction_mono (h.identity_function S) cl.subset,fun x hx y hy => ?_,fun a ha x hx => ?_⟩
  · change r x S at hx
    change r y S at hy
    change h.value (h.identity S) (h.bin (h.restrictBin (X 2) S S) x y) = _
    rw [h.restrictBin_value _ hx hy,h.identity_value (cl.add_mem _ hx _ hy),h.identity_value hx,h.identity_value hy]
  · change r x S at hx
    change h.value (h.identity S) (h.bin (h.restrictBin (X 3) (R 0) S) a x) = _
    rw [h.restrictBin_value _ ha hx,h.identity_value (cl.smul_mem _ ha _ hx),h.identity_value hx]

end InternalModule
end
end Cotorsion.GBC
