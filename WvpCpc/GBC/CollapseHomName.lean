import WvpCpc.GBC.WordCollapse
import WvpCpc.GBC.InterpretHomName

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InternalModule.FreeModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} (L : RelationalLanguage N)
noncomputable section

/-- Compatible homomorphisms on induced substructures at the finite collapse conditions. -/
structure PartialMaps (X Y : M) where
  domain : M → M
  map : M → M
  domain_class : h.ClassMap domain
  map_class : h.ClassMap map
  subset : ∀ p, r p (N.words (h.first X)) → SubsetOf r (domain p) (h.first X)
  covers : ∀ p, r p (N.words (h.first X)) → SubsetOf r (h.range p) (domain p)
  hom : ∀ p, r p (N.words (h.first X)) → L.Hom (L.induced X (domain p)) Y (map p)
  grow : ∀ p, r p (N.words (h.first X)) → ∀ q, r q (N.words (h.first X)) → SubsetOf r p q → SubsetOf r (domain p) (domain q)
  agree : ∀ p, r p (N.words (h.first X)) → ∀ q, r q (N.words (h.first X)) → SubsetOf r p q →
    ∀ x, r x (domain p) → h.value (map q) x = h.value (map p) x

namespace PartialMaps
variable {L} {X Y : M} (F : L.PartialMaps X Y)

theorem map_function {p : M} (mp : r p (N.words (h.first X))) : IsFunction r (F.domain p) (h.first Y) (F.map p) := by
  simpa only [L.induced_carrier] using (F.hom p mp).func

/-- The collapse name represented by the partial homomorphisms. -/
theorem name (sx : L.Structure X) :
    ∃ d, L.HomName (N.collapse (h.first X)) X Y d ∧
      ∀ p, r p (N.words (h.first X)) → ∀ x y, Decides (h := h) d p x y ↔ r x (F.domain p) ∧ h.value (F.map p) x = y := by
  let P := N.collapse (h.first X)
  let A (p x y : M) := r x (F.domain p) ∧ h.value (F.map p) x=y
  let cp := h.classMap_first.comp h h.classMap_first
  let cx := h.classMap_first.comp h h.classMap_second
  have ca : {t | A (h.first (h.first t)) (h.second (h.first t)) (h.second t)} ∈ classes :=
    h.class_conj (cx.membership h (cp.comp h F.domain_class)) (((cp.comp h F.map_class).apply h cx).equalizer h h.classMap_second)
  obtain ⟨d,typed,mem⟩ := HomName.decisions_set P X Y ca
  have iff (p : M) (mp : r p P.carrier) (x y : M) : Decides (h := h) d p x y ↔ A p x y :=
    ⟨fun e => ((mem _ _ _).1 e).2.2, fun e => (mem _ _ _).2
      ⟨⟨mp,F.subset p mp x e.1⟩,e.2 ▸ h.value_mem (F.map_function mp) e.1,e⟩⟩
  refine ⟨d,⟨typed,?_,?_,?_,?_⟩,iff⟩
  · intro p mp q mq le x y dec
    obtain ⟨mx,eq⟩ := (iff _ mp _ _).1 dec
    have pq := (N.collapse_le mp mq).1 le
    exact (iff _ mq _ _).2 ⟨F.grow p mp q mq pq x mx,(F.agree p mp q mq pq x mx).trans eq⟩
  · intro p mp x mx
    obtain ⟨q,mq,le,inside⟩ := N.collapse_dense mp mx
    exact ⟨q,mq,le,_,(iff q mq _ _).2 ⟨F.covers q mq x inside,rfl⟩⟩
  · intro p x y z e e'
    exact ((mem _ _ _).1 e).2.2.2.symm.trans ((mem _ _ _).1 e').2.2.2
  · intro p mp s ms t mt u fu ds
    have ft := sx.tuples s ms t mt
    have entry (i : M) (mi : r i (h.value L.arity s)) := (iff p mp _ _).1 (ds i mi)
    have small := h.IsFunction_of_values ft (fun i mi => (entry i mi).1)
    have inR := (L.mem_induced ms).2 ⟨mt,small⟩
    have eq := h.function_ext (h.compose_function small (F.map_function mp)) fu (fun i mi =>
      (h.compose_value small mi).trans (entry i mi).2)
    exact eq ▸ (F.hom p mp).preserve s ms t inR

/-- If the collapse name is a ground function and all partial maps are injective,
the ground function is injective. -/
theorem injective_ground {f : M} (Fhom : L.Hom X Y f)
    (agree : ∀ p, r p (N.words (h.first X)) → ∀ x, r x (F.domain p) → h.value (F.map p) x=h.value f x)
    (injective : ∀ p, r p (N.words (h.first X)) → Injection h (F.domain p) (h.first Y) (F.map p)) :
    Injection h (h.first X) (h.first Y) f := by
  refine ⟨Fhom.func,fun x mx y my eq => ?_⟩
  obtain ⟨p,mp,_,xp⟩ := N.collapse_dense (N.empty_word (h.first X)) mx
  obtain ⟨q,mq,pq,yq⟩ := N.collapse_dense mp my
  have xq := F.covers q mq x (NaturalNumbers.range_mono ((N.collapse_le mp mq).1 pq) x xp)
  have yq' := F.covers q mq y yq
  exact (injective q mq).inj x xq y yq' ((agree _ mq x xq).trans (eq.trans (agree _ mq y yq').symm))

end PartialMaps
end
end Cotorsion.GBC.RelationalLanguage
