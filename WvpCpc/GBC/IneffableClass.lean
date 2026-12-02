import WvpCpc.GBC.IneffableFamily
import WvpCpc.GBC.WilsonRelations

namespace Cotorsion.GBC.MaterialIneffable
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

private theorem prev {f : M → M} (cf : h.ClassMap f) : h.ClassMap (fun z => f (h.first z)) :=
  h.classMap_first.comp h cf

private theorem allClass {P : M → M → Prop}
    (cp : {p | P (h.first p) (h.second p)} ∈ classes) : {x | ∀ y, P x y} ∈ classes := by
  simpa only [Set.mem_setOf_eq,h.first_pair,h.second_pair] using h.all_pairs_class cp

include h in
private theorem negClass {P : M → Prop} (cp : {x | P x} ∈ classes) : {x | ¬P x} ∈ classes :=
  h.class_neg cp

include h in
private theorem conjClass {P Q : M → Prop} (cp : {x | P x} ∈ classes) (cq : {x | Q x} ∈ classes) :
    {x | P x ∧ Q x} ∈ classes := h.class_conj cp cq

private theorem functionClass {a b f : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) (cf : h.ClassMap f) :
    {x | IsFunction r (a x) (b x) (f x)} ∈ classes := by
  simpa only [h.mem_functions] using cf.membership h (ModelOps.classMap_functions h ca cb)

theorem unbounded_class {κ S : M → M} (ck : h.ClassMap κ) (cs : h.ClassMap S) :
    {x | Unbounded r (κ x) (S x)} ∈ classes := by
  apply h.all_mem_class ck
  apply h.exists_class
  exact conjClass (h:=h) (h.classMap_second.membership h (prev (prev cs)))
    ((prev h.classMap_second).membership h h.classMap_second)

theorem club_class {κ D : M → M} (ck : h.ClassMap κ) (cd : h.ClassMap D) :
    {x | Club h (κ x) (D x)} ∈ classes := by
  have cl : {x | ∀ ξ, r ξ (κ x) → ξ ≠ h.emptySet →
      (∀ η, r η ξ → ∃ d, r d (D x) ∧ r η d ∧ r d ξ) → r ξ (D x)} ∈ classes := by
    apply h.all_mem_class ck
    apply h.implication_class (negClass (h:=h) (h.classMap_second.equalizer h (h.classMap_const _)))
    apply h.implication_class _ (h.classMap_second.membership h (prev cd))
    apply h.all_mem_class h.classMap_second
    apply h.exists_class
    exact conjClass (h:=h) (h.classMap_second.membership h (prev (prev (prev cd))))
      (conjClass (h:=h) ((prev h.classMap_second).membership h h.classMap_second)
        (h.classMap_second.membership h (prev (prev h.classMap_second))))
  convert conjClass (h:=h) (h.subset_class cd ck) (conjClass (h:=h) (unbounded_class ck cd) cl) using 1
  ext p
  exact ⟨fun q => ⟨q.below,q.unbounded,q.closed⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem stationary_class {κ S : M → M} (ck : h.ClassMap κ) (cs : h.ClassMap S) :
    {x | Stationary h (κ x) (S x)} ∈ classes := by
  apply allClass (h:=h)
  apply h.implication_class (club_class (prev ck) h.classMap_second)
  apply h.exists_class
  exact conjClass (h:=h) (h.classMap_second.membership h (prev (prev cs)))
    (h.classMap_second.membership h (prev h.classMap_second))

theorem isList_class {κ S l : M → M} (ck : h.ClassMap κ) (cs : h.ClassMap S) (cl : h.ClassMap l) :
    {x | IsList h (κ x) (S x) (l x)} ∈ classes := by
  apply conjClass (h:=h) (functionClass cs (ck.comp h power_class) cl)
  apply h.all_mem_class cs
  exact h.subset_class ((prev cl).apply h h.classMap_second) h.classMap_second

theorem listProperty_class {κ F : M → M} (ck : h.ClassMap κ) (cf : h.ClassMap F) :
    {x | ListProperty h (κ x) (F x)} ∈ classes := by
  apply h.all_mem_class cf
  apply allClass (h:=h)
  apply h.implication_class (isList_class (prev (prev ck)) (prev h.classMap_second) h.classMap_second)
  apply h.exists_class
  apply conjClass (h:=h) (h.subset_class h.classMap_second (prev (prev (prev ck))))
  apply h.exists_class
  apply conjClass (h:=h) (h.classMap_second.membership h (prev (prev (prev (prev cf)))))
  apply h.all_mem_class h.classMap_second
  exact conjClass (h:=h) (h.classMap_second.membership h (prev (prev (prev (prev h.classMap_second)))))
    (((prev (prev (prev h.classMap_second))).apply h h.classMap_second).equalizer h
      (h.classMap_interSet (prev (prev h.classMap_second)) h.classMap_second))

theorem family_class {κ F : M → M} (ck : h.ClassMap κ) (cf : h.ClassMap F) : {x | Family h (κ x) (F x)} ∈ classes := by
  have below : {x | ∀ S, r S (F x) → SubsetOf r S (κ x)} ∈ classes :=  h.all_mem_class cf (h.subset_class h.classMap_second (prev ck))
  have up : {x | ∀ S, r S (F x) → ∀ T, SubsetOf r S T → SubsetOf r T (κ x) → r T (F x)} ∈ classes := by
    apply h.all_mem_class cf
    apply allClass (h:=h)
    exact h.implication_class (h.subset_class (prev h.classMap_second) h.classMap_second)
      (h.implication_class (h.subset_class h.classMap_second (prev (prev ck)))
        (h.classMap_second.membership h (prev (prev cf))))
  have stat : {x | ∀ S, r S (F x) → Stationary h (κ x) S} ∈ classes :=  h.all_mem_class cf (stationary_class (prev ck) h.classMap_second)
  have rem : {x | ∀ S, r S (F x) → r (h.diffSet S (h.upair h.emptySet h.emptySet)) (F x)} ∈ classes :=  h.all_mem_class cf ((h.classMap_diffSet h.classMap_second
    (h.classMap_const (h.upair h.emptySet h.emptySet))).membership h (prev cf))
  convert conjClass (h:=h) below (conjClass (h:=h) up (conjClass (h:=h) stat
    (conjClass (h:=h) rem (listProperty_class ck cf)))) using 1
  ext p
  exact ⟨fun q => ⟨fun _ hs => q.below hs,fun _ hs _ => q.upward hs,
    fun _ hs => q.stationary hs,fun _ hs => q.remove_zero hs,q.lists⟩,
    fun ⟨a,b,c,d,e⟩ => ⟨fun {_} hs => a _ hs,fun {_ _} hs => b _ hs _,fun {_} hs => c _ hs,
      fun {_} hs => d _ hs,e⟩⟩

theorem regular_class {κ : M → M} (ck : h.ClassMap κ) : {x | Regular h (κ x)} ∈ classes := by
  apply h.all_mem_class ck
  apply allClass (h:=h)
  apply h.implication_class (functionClass (prev h.classMap_second) (prev (prev ck)) h.classMap_second)
  apply negClass (h:=h)
  apply h.all_mem_class (prev (prev ck))
  apply h.exists_class
  exact conjClass (h:=h) (h.classMap_second.membership h (prev (prev (prev h.classMap_second))))
    ((prev h.classMap_second).membership h ((prev (prev h.classMap_second)).apply h h.classMap_second))

theorem completelyIneffable_class (N : NaturalNumbers h) {κ S : M → M} (ck : h.ClassMap κ) (cs : h.ClassMap S) :
    {x | CompletelyIneffable N (κ x) (S x)} ∈ classes := by
  apply conjClass (h:=h) (ck.preimage h h.ordinalClass_mem)
  apply conjClass (h:=h) ((h.classMap_const N.set).membership h ck)
  apply conjClass (h:=h) (h.all_mem_class ck (negClass (h:=h) (CardLE.definable (prev ck) h.classMap_second)))
  apply conjClass (h:=h) (regular_class ck)
  apply h.exists_class
  exact conjClass (h:=h) (family_class (prev ck) h.classMap_second) ((prev cs).membership h h.classMap_second)

def I (N : NaturalNumbers h) : Set M := {κ | CompletelyIneffable N κ κ}

theorem I_mem_classes (N : NaturalNumbers h) : I N ∈ classes :=
  completelyIneffable_class N h.classMap_id h.classMap_id

variable (N : NaturalNumbers h) {U : M → M} (cu : h.ClassMap U)

def agreementClass : Set M :=
  {p | h.second p ∈ I N ∧ U (h.second p) = h.interSet (U (h.first p)) (h.second p)}

include cu in
theorem agreementClass_mem : agreementClass N (U:=U) ∈ classes :=
  conjClass (h:=h) (h.classMap_second.preimage h (I_mem_classes N))
    ((h.classMap_second.comp h cu).equalizer h (h.classMap_interSet (h.classMap_first.comp h cu) h.classMap_second))

def agreement (κ : M) : M := h.classSection (agreementClass_mem N cu) κ κ

@[simp] theorem mem_agreement {κ ξ : M} :
    r ξ (agreement N cu κ) ↔ r ξ κ ∧ ξ ∈ I N ∧ U ξ = h.interSet (U κ) ξ := by
  simp [agreement,h.mem_classSection,agreementClass]

theorem agreement_class : h.ClassMap (agreement N cu) :=
  h.classMap_classSection (agreementClass_mem N cu) h.classMap_id h.classMap_id


/-- The I-list with value ∅ off I. -/
def extendList (ξ : M) : M := by
  classical
  exact if ξ ∈ I N then U ξ else h.emptySet

include cu in
theorem extendList_class : h.ClassMap (extendList N (U:=U)) :=
  Model.ClassMap.ite h (I_mem_classes N) cu (h.classMap_const h.emptySet)

theorem extendList_below (sub : ∀ ξ, ξ ∈ I N → SubsetOf r (U ξ) ξ) (ξ : M) :
    SubsetOf r (extendList N (U:=U) ξ) ξ := by
  classical
  by_cases hi : ξ ∈ I N
  · simpa only [extendList,if_pos hi] using sub ξ hi
  · simp only [extendList,if_neg hi]
    exact fun x hx => (h.not_mem_empty x hx).elim

theorem agreement_extendList {κ : M} (hk : κ ∈ I N) :
    agreement N (extendList_class N cu) κ = agreement N cu κ := by
  classical
  apply h.extensional
  intro ξ
  simp only [mem_agreement]
  constructor <;> rintro ⟨xk,xi,eqn⟩ <;> refine ⟨xk,xi,?_⟩
  · simpa only [extendList,if_pos xi,if_pos hk] using eqn
  · simpa only [extendList,if_pos xi,if_pos hk] using eqn

end
end Cotorsion.GBC.MaterialIneffable
