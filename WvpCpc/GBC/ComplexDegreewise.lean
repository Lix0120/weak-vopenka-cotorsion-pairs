import WvpCpc.GBC.ComplexMaps

namespace Cotorsion.GBC.InternalModule.Complex
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {R : RingFields M}
noncomputable section
variable (K : Complex h R)
theorem tuple_mem {t : Fin 3 → M} (m : ∀ i, r (t i) (K.term i 0)) : r (h.tupleCode t) K.carrier := (h.mem_tupleSet _ _).2 ⟨t,m,rfl⟩
theorem entry_mem {x : M} (mx : r x K.carrier) (i : Fin 3) : r (h.tupleEntry i x) (K.term i 0) := by
  obtain ⟨t,mt,rfl⟩ := (h.mem_tupleSet _ _).1 mx
  exact (h.tupleEntry_code t i).symm ▸ mt i
theorem tuple_ext {x y : M} (mx : r x K.carrier) (my : r y K.carrier) (e : ∀ i : Fin 3, h.tupleEntry i x=h.tupleEntry i y) : x=y := by
  obtain ⟨t,_,rfl⟩ := (h.mem_tupleSet _ _).1 mx
  obtain ⟨s,_,rfl⟩ := (h.mem_tupleSet _ _).1 my
  exact congrArg h.tupleCode (funext fun i => (h.tupleEntry_code t i).symm.trans ((e i).trans (h.tupleEntry_code s i)))
def insert (i : Fin 3) (x : M) := h.tupleCode (fun j : Fin 3 => if j=i then x else K.term j 1)
theorem insert_mem {i : Fin 3} {x : M} (mx : r x (K.term i 0)) : r (K.insert i x) K.carrier := by
  apply K.tuple_mem
  intro j
  split_ifs with eq
  · exact eq ▸ mx
  · exact (K.term_module j).zero_mem
theorem entry_insert (i : Fin 3) (x : M) : h.tupleEntry i (K.insert i x)=x := (h.tupleEntry_code _ _).trans (if_pos rfl)
theorem entry_zero (i : Fin 3) : h.tupleEntry i (K.total 1)=K.term i 1 := h.tupleEntry_code (fun j : Fin 3 => K.term j 1) i
theorem insert_zero (i : Fin 3) : K.insert i (K.term i 1)=K.total 1 := by
  have eq : (fun j : Fin 3 => if j=i then K.term i 1 else K.term j 1)=(fun j => K.term j 1) := by
    funext j
    by_cases e : j=i
    · simp only [e,ite_true]
    · simp only [if_neg e]
  exact congrArg h.tupleCode eq

namespace Hom
variable {K L N : Complex h R} (F : Hom K L) (G : Hom L N)
theorem map_insert {i : Fin 3} {x : M} (mx : r x (K.term i 0)) : h.value F.totalMap (K.insert i x)=L.insert i (h.value (F.map i) x) := by
  rw [F.totalMap_value (K.insert_mem mx)]
  apply congrArg h.tupleCode
  funext j
  simp only [insert,h.tupleEntry_code]
  split_ifs with e
  · rw [e]
  · exact (F.linear j).map_zero h (K.term_module j) (L.term_module j)

def DegreewiseExact := ∀ i, ExactSequence h (R 0) (K.term i) (L.term i) (N.term i) (F.map i) (G.map i)
variable (A : RingAxioms h R)
include A in
theorem exact_iff :
    ExactSequence h (TriangularRing.fields (h:=h) R 0) K.total L.total N.total F.totalMap G.totalMap ↔ F.DegreewiseExact G := by
  let LF := F.totalMap_linear A
  let LG := G.totalMap_linear A
  let mN := N.total_module A
  constructor
  · intro E i
    refine ⟨F.linear i,G.linear i,?_,?_,?_⟩
    · intro x mx y my eq
      have e := E.injective _ (K.insert_mem mx) _ (K.insert_mem my) ((F.map_insert mx).trans ((congrArg (L.insert i) eq).trans (F.map_insert my).symm))
      exact (K.entry_insert i x).symm.trans ((congrArg (h.tupleEntry i) e).trans (K.entry_insert i y))
    · intro z mz
      obtain ⟨y,my,ey⟩ := E.surjective _ (N.insert_mem mz)
      exact ⟨_,L.entry_mem my i,(G.entry my i).symm.trans ((congrArg (h.tupleEntry i) ey).trans (N.entry_insert i z))⟩
    · intro y my
      constructor
      · intro eq
        have e := (G.map_insert my).trans ((congrArg (N.insert i) eq).trans (N.insert_zero i))
        obtain ⟨x,mx,ex⟩ := (E.exact _ (L.insert_mem my)).1 e
        exact ⟨_,K.entry_mem mx i,(F.entry mx i).symm.trans ((congrArg (h.tupleEntry i) ex).trans (L.entry_insert i y))⟩
      · rintro ⟨x,mx,ex⟩
        have e := (E.exact _ (L.insert_mem my)).2 ⟨_,K.insert_mem mx,(F.map_insert mx).trans (congrArg (L.insert i) ex)⟩
        exact (congrArg (h.value (G.map i)) (L.entry_insert i y)).symm.trans ((G.entry (L.insert_mem my) i).symm.trans ((congrArg (h.tupleEntry i) e).trans (N.entry_zero i)))
  · intro E
    refine ⟨LF,LG,?_,?_,?_⟩
    · intro x mx y my e
      apply K.tuple_ext mx my
      intro i
      exact (E i).injective _ (K.entry_mem mx i) _ (K.entry_mem my i) ((F.entry mx i).symm.trans ((congrArg (h.tupleEntry i) e).trans (F.entry my i)))
    · intro y my
      choose x m ex using fun i => (E i).surjective _ (N.entry_mem my i)
      refine ⟨_,L.tuple_mem m,N.tuple_ext (h.value_mem LG.func (L.tuple_mem m)) my (fun i=>?_)⟩
      exact (G.entry (L.tuple_mem m) i).trans ((congrArg (h.value (G.map i)) (h.tupleEntry_code x i)).trans (ex i))
    · intro y my
      constructor
      · intro e
        have ez (i : Fin 3) := (G.entry my i).symm.trans ((congrArg (h.tupleEntry i) e).trans (N.entry_zero i))
        choose x m ex using fun i=>( (E i).exact _ (L.entry_mem my i)).1 (ez i)
        refine ⟨_,K.tuple_mem m,L.tuple_ext (h.value_mem LF.func (K.tuple_mem m)) my (fun i=>?_)⟩
        exact (F.entry (K.tuple_mem m) i).trans ((congrArg (h.value (F.map i)) (h.tupleEntry_code x i)).trans (ex i))
      · rintro ⟨x,mx,ex⟩
        apply N.tuple_ext (h.value_mem LG.func my) mN.zero_mem
        intro i
        exact (G.entry my i).trans (((E i).exact _ (L.entry_mem my i)).2 ⟨_,K.entry_mem mx i,(F.entry mx i).symm.trans (congrArg (h.tupleEntry i) ex)⟩ |>.trans (N.entry_zero i).symm)

end Hom
end
end Cotorsion.GBC.InternalModule.Complex
