import WvpCpc.GBC.PIDGenericPower
import WvpCpc.GBC.ForcingAntichains

namespace Cotorsion.GBC.ForcingOrder
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

/-- The mixing lemma for material names on an antichain. -/
theorem mixing {A : M} (typed : SubsetOf r A P.carrier) (ant : Antichain.IsAntichain (r:=r) P.Compatible A)
    (f : M → M) (cf : h.ClassMap f) : ∃ b, ∀ a, r a A → P.ForcesEq b (f a) a := by
  let children := h.unionSet (h.classImage (cf.comp h h.classMap_domain) A)
  let T (x s : M) := ∃ a, r a A ∧ P.Le s a ∧ P.ForcesMem x (f a) s
  have ct : {v | T (h.first v) (h.second v)} ∈ classes := by
    let s := h.classMap_first.comp h h.classMap_second
    apply h.exists_class
    exact h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
      ((s.pair h h.classMap_second).membership h (h.classMap_const _))
      (P.forcesMem_class (h.classMap_first.comp h h.classMap_first) (h.classMap_second.comp h cf) s))
  refine ⟨P.nameOf (T:=T) children ct,?_⟩
  intro a ma
  apply (P.forcesEq_ext (typed a ma)).2
  intro x q mq qa
  constructor
  · intro mem
    apply P.forcesMem_of_dense
    intro s ms sq
    obtain ⟨t,mt,ts,y,v,e,mv,tv,xy⟩ := mem s ms sq
    obtain ⟨_,_,b,mb,vb,ent⟩ := (P.nameOf_entries _ ct).1 e
    have ta := P.trans _ mt _ ms _ (typed a ma) ts (P.trans _ ms _ mq _ (typed a ma) sq qa)
    have ba := ant b mb a ma ⟨t,mt,P.trans _ mt _ mv _ (typed b mb) tv vb,ta⟩
    subst b
    exact ⟨t,mt,ts,P.forcesMem_congr mt (P.forcesEq_symm mt xy) (P.forcesEq_refl _ _ mt)
      (P.forcesMem_mono mv mt tv ent)⟩
  · intro mem s ms sq
    obtain ⟨t,mt,ts,y,v,e,mv,tv,xy⟩ := mem s ms sq
    have ta := P.trans _ mt _ ms _ (typed a ma) ts (P.trans _ ms _ mq _ (typed a ma) sq qa)
    have yc : r y children := (h.mem_unionSet _ _).2 ⟨_,(h.mem_classImage (cf.comp h h.classMap_domain) _ _).2 ⟨a,ma,rfl⟩,
      h.mem_domain.2 ⟨v,h.graphEntry_iff.2 e⟩⟩
    exact ⟨t,mt,ts,y,t,(P.nameOf_entries _ ct).2 ⟨yc,mt,a,ma,ta,P.forcesMem_of_entry e mv mt tv⟩,mt,P.refl _ mt,xy⟩

theorem forClasses_ex {k n : ℕ} (K : Fin k → P.ClassName) (φ : Elementary k (n+1)) (v : Fin n → M) {p : M} :
    P.ForClasses K φ.ex v p ↔ ∀ q, r q P.carrier → P.Le q p →
      ∃ t, r t P.carrier ∧ P.Le t q ∧ ∃ x, P.ForClasses K φ (Fin.cons x v) t := by
  constructor
  · intro f q mq qp
    by_contra! absent
    exact f q mq qp (fun x t mt tq => absent t mt tq x)
  · intro f q mq qp no
    obtain ⟨t,mt,tq,x,yes⟩ := f q mq qp
    exact no x t mt tq yes

/-- The forcing maximum principle in a material GBC model, with class parameters. -/
theorem maximumPrinciple {k n : ℕ} (K : Fin k → P.ClassName) (φ : Elementary k (n+1)) (v : Fin n → M) {p : M}
    (mp : r p P.carrier) (yes : P.ForClasses K φ.ex v p) : ∃ x, P.ForClasses K φ (Fin.cons x v) p := by
  let F := {z | P.ForClasses K φ (Fin.cons (h.second z) v) (h.first z)}
  let V : Fin (n+1) → M → M := Fin.cons h.second (fun i _ => v i)
  have cl : F ∈ classes := by
    have c := P.forClasses_class K φ V (fun i => Fin.cases h.classMap_second (fun i => h.classMap_const _) i) h.classMap_first
    convert c using 1
    ext z
    have e : (fun i => V i z)=Fin.cons (h.second z) v := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    simp only [F,Set.mem_setOf_eq,e]
  have rel (q x : M) : Rel r F q x ↔ P.ForClasses K φ (Fin.cons x v) q := by simp [h.rel_iff,F]
  obtain ⟨f,cf,chosen⟩ := h.choiceMap cl
  let W := {q | P.Le q p ∧ ∃ x, P.ForClasses K φ (Fin.cons x v) q}
  have cW : W ∈ classes := h.class_conj ((h.classMap_id.pair h (h.classMap_const p)).membership h (h.classMap_const P.order)) (h.exists_class cl)
  obtain ⟨S,mS⟩ := h.separation _ cW P.carrier
  have spec {q : M} : r q S ↔ r q P.carrier ∧ P.Le q p ∧ ∃ x, P.ForClasses K φ (Fin.cons x v) q := mS q
  obtain ⟨A,sub,ant,maximal⟩ := Antichain.maximal P.Compatible (fun c d => P.compatible_class c d) S
    (fun q m => P.compatible_refl (spec.1 m).1) (fun {_ _} c => P.compatible_symm c)
  have typed : SubsetOf r A P.carrier := fun a ma => (spec.1 (sub a ma)).1
  obtain ⟨b,mix⟩ := P.mixing typed ant f cf
  refine ⟨b,P.forClasses_of_dense K φ _ mp ?_⟩
  intro q mq qp
  obtain ⟨t,mt,tq,x,good⟩ := (P.forClasses_ex K φ v).1 yes q mq qp
  obtain ⟨a,ma,s,ms,st,sa⟩ := maximal _ (spec.2 ⟨mt,P.trans _ mt _ mq _ mp tq qp,_,good⟩)
  obtain ⟨_,_,y,fy⟩ := spec.1 (sub _ ma)
  have value := (rel _ _).1 (chosen a ⟨y,(rel _ _).2 fy⟩)
  have eq := P.forcesEq_symm ms (P.forcesEq_mono (typed _ ma) ms sa (mix _ ma))
  have both := P.forClasses_mono K φ _ (typed _ ma) ms sa value
  exact ⟨s,ms,P.trans _ ms _ mt _ mq st tq,P.forClasses_congr K φ (v:=Fin.cons (f a) v) (w:=Fin.cons b v) ms
    (fun i => Fin.cases eq (fun j => P.forcesEq_refl (v j) _ ms) i) both⟩

end
end Cotorsion.GBC.ForcingOrder
