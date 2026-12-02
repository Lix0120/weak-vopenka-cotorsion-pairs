import WvpCpc.GBC.PIDFormulaForcing

namespace Cotorsion.GBC.ForcingOrder.Generic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G)
noncomputable section

def nameSetoid : Setoid M where
  r a b := ∃ p ∈ G, P.ForcesEq a b p
  iseqv := {
    refl := fun a => by obtain ⟨p,pg⟩ := g.inhabited; exact ⟨p,pg,P.forcesEq_refl a p (g.typed pg)⟩
    symm := fun ⟨p,pg,e⟩ => ⟨p,pg,P.forcesEq_symm (g.typed pg) e⟩
    trans := fun ⟨p,pg,e⟩ ⟨q,qg,f⟩ => by
      obtain ⟨t,tg,tp,tq⟩ := g.dir pg qg
      exact ⟨t,tg,P.forcesEq_trans (g.typed tg) (P.forcesEq_mono (g.typed pg) (g.typed tg) tp e)
        (P.forcesEq_mono (g.typed qg) (g.typed tg) tq f)⟩ }

def Extension := Quotient g.nameSetoid

def val (a : M) : g.Extension := Quotient.mk _ a

theorem val_eq {a b : M} : g.val a=g.val b ↔ ∃ p ∈ G, P.ForcesEq a b p := Quotient.eq

private theorem mem_congr {a b x y : M} (ab : g.val a = g.val b) (xy : g.val x = g.val y)
    (ax : ∃ p ∈ G, P.ForcesMem a x p) : ∃ p ∈ G, P.ForcesMem b y p := by
  obtain ⟨p,pg,ee⟩ := g.val_eq.1 ab
  obtain ⟨q,qg,ff⟩ := g.val_eq.1 xy
  obtain ⟨s,sg,aa⟩ := ax
  obtain ⟨u,ug,up,uq⟩ := g.dir pg qg
  obtain ⟨t,tg,tu,ts⟩ := g.dir ug sg
  have mono {a b z : M} (zg : z ∈ G) (uz : P.Le u z) (e : P.ForcesEq a b z) := P.forcesEq_mono
    (g.typed zg) (g.typed tg) (P.trans _ (g.typed tg) _ (g.typed ug) _ (g.typed zg) tu uz) e
  exact ⟨t,tg,P.forcesMem_congr (g.typed tg) (mono pg up ee) (mono qg uq ff) (P.forcesMem_mono (g.typed sg) (g.typed tg) ts aa)⟩

def member (a b : g.Extension) : Prop :=
  Quotient.liftOn₂ a b (fun x y => ∃ p ∈ G, P.ForcesMem x y p) (by
    intro a x b y ab xy
    have e := g.val_eq.2 ab
    have f := g.val_eq.2 xy
    exact propext ⟨g.mem_congr e f,g.mem_congr e.symm f.symm⟩)

theorem val_mem {a b : M} : g.member (g.val a) (g.val b) ↔ ∃ p ∈ G, P.ForcesMem a b p := Iff.rfl

include h in
private theorem orClass {A B : M → Prop} (a : {v | A v} ∈ classes) (b : {v | B v} ∈ classes) :
    {v | A v ∨ B v} ∈ classes := by
  convert h.implication_class (h.class_neg a) b using 1
  ext t
  change A t ∨ B t ↔ (¬A t → B t)
  tauto

/-- Interpretation of a class name in the generic quotient. -/
def classVal (S : P.ClassName) : Set g.Extension := fun z => Quotient.liftOn z (fun a => ∃ p ∈ G, S.holds a p) (by
  intro a b ab
  have e := g.val_eq.2 ab
  have same {x y : M} (eq : g.val x = g.val y) : (∃ p ∈ G, S.holds x p) → ∃ p ∈ G, S.holds y p := by
    rintro ⟨q,qg,yes⟩
    obtain ⟨p,pg,eq⟩ := g.val_eq.1 eq
    obtain ⟨t,tg,tp,tq⟩ := g.dir pg qg
    exact ⟨t,tg,S.respects (g.typed tg) (P.forcesEq_mono (g.typed pg) (g.typed tg) tp eq) (S.mono (g.typed qg) (g.typed tg) tq yes)⟩
  exact propext ⟨same e,same e.symm⟩)

theorem mem_classVal (S : P.ClassName) (x : M) : g.val x ∈ g.classVal S ↔ ∃ p ∈ G, S.holds x p := Iff.rfl

variable {k : ℕ} (K : Fin k → P.ClassName)

include g in
private theorem incompatible_class_truth {n : ℕ} (φ : Elementary k n) (v : Fin n → M) {p q : M} (pg : p ∈ G) (qg : q ∈ G)
    (yes : P.ForClasses K φ v p) (no : P.ForClasses K φ.neg v q) : False := by
  obtain ⟨t,tg,tp,tq⟩ := g.dir pg qg
  exact no t (g.typed tg) tq (P.forClasses_mono K φ _ (g.typed pg) (g.typed tg) tp yes)

theorem class_forcing_theorem {n : ℕ} (φ : Elementary k n) (v : Fin n → M) :
    φ.realize g.member (fun i => g.classVal (K i)) (fun i => g.val (v i)) ↔ ∃ p ∈ G, P.ForClasses K φ v p := by
  classical
  induction φ with
  | falsum => exact ⟨False.elim,fun ⟨_,_,no⟩ => no⟩
  | eq => exact g.val_eq
  | mem => exact g.val_mem
  | pred i _ => exact g.mem_classVal (K i) _
  | imp φ ψ ih jh =>
    change (_ → _) ↔ _
    rw [ih v,jh v]
    constructor
    · intro implication
      let A (q : M) := P.ForClasses K (φ.imp ψ) v q ∨ (P.ForClasses K φ v q ∧ P.ForClasses K ψ.neg v q)
      have fc (θ : Elementary k _) := P.forClasses_class K θ (fun i _ => v i) (fun _ => h.classMap_const _) h.classMap_id
      have cA : {q | A q} ∈ classes := orClass (h:=h) (fc (φ.imp ψ)) (h.class_conj (fc φ) (fc ψ.neg))
      obtain ⟨p,pg⟩ := g.inhabited
      obtain ⟨t,tg,result⟩ := g.meets_below pg cA (fun q mq _ => by
        by_cases yes : P.ForClasses K (φ.imp ψ) v q
        · exact ⟨q,mq,P.refl _ mq,Or.inl yes⟩
        · change ¬∀ s, r s P.carrier → P.Le s q → P.ForClasses K φ v s → P.ForClasses K ψ v s at yes
          push_neg at yes
          obtain ⟨s,ms,sq,φs,no⟩ := yes
          obtain ⟨t,mt,ts,neg⟩ := P.forClasses_negative_extension K ψ v ms no
          exact ⟨t,mt,P.trans _ mt _ ms _ mq ts sq,Or.inr ⟨P.forClasses_mono K φ _ ms mt ts φs,neg⟩⟩)
      rcases result with f | ⟨φt,neg⟩
      · exact ⟨t,tg,f⟩
      · obtain ⟨s,sg,ψs⟩ := implication ⟨t,tg,φt⟩
        exact (g.incompatible_class_truth K ψ v sg tg ψs neg).elim
    · rintro ⟨p,pg,f⟩ ⟨q,qg,φq⟩
      obtain ⟨t,tg,tp,tq⟩ := g.dir pg qg
      exact ⟨t,tg,f t (g.typed tg) tp (P.forClasses_mono K φ _ (g.typed qg) (g.typed tg) tq φq)⟩
  | all φ ih =>
    have ext (x : M) : Fin.cons (g.val x) (fun i => g.val (v i))=(fun i => g.val ((Fin.cons x v : Fin (_+1) → M) i)) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    constructor
    · intro all
      let A (q : M) := P.ForClasses K (.all φ) v q ∨ ∃ x, P.ForClasses K φ.neg (Fin.cons x v) q
      have cA : {q | A q} ∈ classes := by
        apply orClass (h:=h) (P.forClasses_class K (.all φ) (fun i _ => v i) (fun _ => h.classMap_const _) h.classMap_id)
        apply h.exists_class
        let w : Fin (_+1) → M → M := Fin.cons h.second (fun j _ => v j)
        have c := P.forClasses_class K φ.neg w (fun i => Fin.cases h.classMap_second (fun _ => h.classMap_const _) i) h.classMap_first
        convert c using 1
        ext t
        have e : (fun i => w i t) = Fin.cons (h.second t) v := by funext i; exact Fin.cases rfl (fun _ => rfl) i
        rw [Set.mem_setOf_eq,Set.mem_setOf_eq,e]
      obtain ⟨p,pg⟩ := g.inhabited
      obtain ⟨t,tg,dec⟩ := g.meets_below pg cA (fun q mq _ => by
        by_cases yes : P.ForClasses K (.all φ) v q
        · exact ⟨q,mq,P.refl _ mq,Or.inl yes⟩
        · change ¬∀ x, P.ForClasses K φ (Fin.cons x v) q at yes
          push_neg at yes
          obtain ⟨x,no⟩ := yes
          obtain ⟨t,mt,tq,neg⟩ := P.forClasses_negative_extension K φ _ mq no
          exact ⟨t,mt,tq,Or.inr ⟨x,neg⟩⟩)
      rcases dec with ok | ⟨x,neg⟩
      · exact ⟨_,tg,ok⟩
      · obtain ⟨q,qg,yes⟩ := (ih (Fin.cons x v)).1 (ext x ▸ all (g.val x))
        exact (g.incompatible_class_truth K φ _ qg tg yes neg).elim
    · rintro ⟨p,pg,all⟩ n
      obtain ⟨x,rfl⟩ := Quotient.exists_rep n
      exact (ext x).symm ▸ (ih (Fin.cons x v)).2 ⟨p,pg,all x⟩


theorem forcing_theorem {n : ℕ} (φ : Elementary 0 n) (v : Fin n → M) :
    φ.realize g.member Fin.elim0 (fun i => g.val (v i)) ↔ ∃ p ∈ G, P.Forces φ v p := by
  have e : (fun i : Fin 0 => g.classVal (Fin.elim0 i))=Fin.elim0 := funext (fun i => i.elim0)
  simpa only [e] using g.class_forcing_theorem Fin.elim0 φ v

end
end Cotorsion.GBC.ForcingOrder.Generic
