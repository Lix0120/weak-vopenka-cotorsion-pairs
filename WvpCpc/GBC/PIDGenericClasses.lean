import WvpCpc.GBC.PIDGenericPower

namespace Cotorsion.GBC.ForcingOrder
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G)
noncomputable section

/-- The class name defined by an elementary formula with set and class parameters. -/
def classOfFormula {k n : ℕ} (K : Fin k → P.ClassName) (φ : Elementary k (n+1)) (v : Fin n → M) : P.ClassName where
  holds a p := P.ForClasses K φ (Fin.cons a v) p
  definable := by
    intro a p ca cp
    let w : Fin (n+1) → M → M := Fin.cons a (fun j _ => v j)
    have cl := P.forClasses_class K φ w (fun i => Fin.cases ca (fun _ => h.classMap_const _) i) cp
    convert cl using 1
    ext t
    have e : (fun i => w i t) = Fin.cons (a t) v := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    rw [Set.mem_setOf_eq,Set.mem_setOf_eq,e]
  mono mp mq qp := P.forClasses_mono K φ _ mp mq qp
  regular mp dense := P.forClasses_of_dense K φ _ mp dense
  respects {a b p} mp eq := P.forClasses_congr K φ (v:=Fin.cons a v) (w:=Fin.cons b v) mp
    (fun i => Fin.cases eq (fun _ => P.forcesEq_refl _ _ mp) i)

namespace Generic

def extensionClasses : Set (Set g.Extension) := Set.range g.classVal

theorem comprehension {k n : ℕ} (φ : Elementary k (n+1)) (K : Fin k → Set g.Extension)
    (cl : ∀ i, K i ∈ g.extensionClasses) (v : Fin n → g.Extension) : φ.classOf g.member K v ∈ g.extensionClasses := by
  choose L spec using cl
  choose w ew using fun i => Quotient.exists_rep (v i)
  have eqK : (fun i => g.classVal (L i))=K := funext spec
  refine ⟨classOfFormula L φ w,?_⟩
  ext a
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  change (∃ p ∈ G, P.ForClasses L φ (Fin.cons x w) p) ↔ φ.realize g.member K (Fin.cons (g.val x) v)
  rw [← g.class_forcing_theorem L φ (Fin.cons x w),eqK]
  have e : (fun i => g.val ((Fin.cons x w : Fin (n+1) → M) i))=Fin.cons (g.val x) v := by
    funext i
    exact Fin.cases rfl (fun j => ew j) i
  rw [e]

theorem separation {A : Set g.Extension} (cl : A ∈ g.extensionClasses) (a : g.Extension) :
    ∃ b, ∀ x, g.member x b ↔ g.member x a ∧ x ∈ A := by
  obtain ⟨k,rfl⟩ := cl
  obtain ⟨y,rfl⟩ := Quotient.exists_rep a
  let test (v p : M) := P.ForcesMem v y p ∧ k.holds v p
  have ctest : {u | test (h.first u) (h.second u)} ∈ classes := h.class_conj
    (P.forcesMem_class h.classMap_first (h.classMap_const _) h.classMap_second) (k.definable h.classMap_first h.classMap_second)
  refine ⟨g.val (P.nameOf (T:=test) (h.domain y) ctest),fun x => ?_⟩
  rw [g.member_nameOf]
  constructor
  · rintro ⟨v,_,rfl,p,pg,yes,ok⟩
    exact ⟨g.val_mem.2 ⟨p,pg,yes⟩,(g.mem_classVal k v).2 ⟨p,pg,ok⟩⟩
  · rintro ⟨mem,inA⟩
    obtain ⟨v,s,entry,sg,rfl⟩ := g.member_val.1 mem
    obtain ⟨p,pg,holds⟩ := (g.mem_classVal k v).1 inA
    obtain ⟨t,tg,ts,tp⟩ := g.dir sg pg
    exact ⟨v,h.mem_domain.2 ⟨_,h.graphEntry_iff.2 entry⟩,rfl,t,tg,P.forcesMem_of_entry entry (g.typed sg) (g.typed tg) ts,
      k.mono (g.typed pg) (g.typed tg) tp holds⟩

set_option maxHeartbeats 1500000 in
theorem replacement {A : Set g.Extension} (cl : A ∈ g.extensionClasses) (x : g.Extension)
    (fn : ∀ z, g.member z x → ∃! y, Rel g.member A z y) :
    ∃ s, ∀ y, g.member y s ↔ ∃ z, g.member z x ∧ Rel g.member A z y := by
  obtain ⟨R,rfl⟩ := cl
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  let φ : Elementary 1 2 := .relation 0 0 1
  let T (z y p : M) := P.ForClasses (fun _ => R) φ ![z,y] p
  have cT {z y p : M → M} (cz : h.ClassMap z) (cy : h.ClassMap y) (cp : h.ClassMap p) :
      {i | T (z i) (y i) (p i)} ∈ classes :=
    P.forClasses_class (fun _ => R) φ ![z,y] (fun i => by fin_cases i <;> assumption) cp
  have interp {z y : M} : Rel g.member (g.classVal R) (g.val z) (g.val y) ↔ ∃ p ∈ G, T z y p := by
    exact (Elementary.realize_relation g.member (fun _ => g.classVal R) (fun i => g.val (![z,y] i)) 0 0 1).symm.trans
      (g.class_forcing_theorem (fun _ => R) φ ![z,y])
  let S := {u | T (h.first (h.first u)) (h.second u) (h.second (h.first u))}
  have cS : S ∈ classes := cT (h.classMap_first.comp h h.classMap_first) h.classMap_second (h.classMap_first.comp h h.classMap_second)
  obtain ⟨F,cF,pick⟩ := h.choiceMap cS
  have rel (u y : M) : Rel r S u y ↔ T (h.first u) y (h.second u) := by simp [S,h.rel_iff]
  let U := h.classImage cF (h.product (h.domain a) P.carrier)
  let cond (y p : M) := ∃ z, r z (h.domain a) ∧ P.ForcesMem z a p ∧ T z y p
  have ctest : {u | cond (h.first u) (h.second u)} ∈ classes := by
    apply h.exists_class
    let y := h.classMap_first.comp h h.classMap_first
    let p := h.classMap_first.comp h h.classMap_second
    exact h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
      (P.forcesMem_class h.classMap_second (h.classMap_const _) p) (cT h.classMap_second y p))
  refine ⟨g.val (P.nameOf (T:=cond) U ctest),fun y => ?_⟩
  rw [g.member_nameOf]
  constructor
  · rintro ⟨v,_,rfl,p,pg,z,_,za,yes⟩
    exact ⟨g.val z,g.val_mem.2 ⟨p,pg,za⟩,interp.2 ⟨p,pg,yes⟩⟩
  · rintro ⟨z,za,zy⟩
    obtain ⟨b,s,ent,sg,rfl⟩ := g.member_val.1 za
    obtain ⟨d,rfl⟩ := Quotient.exists_rep y
    obtain ⟨q,qg,bd⟩ := interp.1 zy
    obtain ⟨p,pg,ps,pq⟩ := g.dir sg qg
    let u := h.opair b p
    have here : T b d p := P.forClasses_mono (fun _ => R) φ ![b,d] (g.typed qg) (g.typed pg) pq bd
    have ex : ∃ v, Rel r S u v := ⟨d,(rel u d).2 (by simpa only [u,h.first_pair,h.second_pair] using here)⟩
    have yes : T b (F u) p := by simpa only [u,h.first_pair,h.second_pair] using (rel u _).1 (pick u ex)
    have inD := h.mem_domain.2 ⟨_,h.graphEntry_iff.2 ent⟩
    exact ⟨F u,(h.mem_classImage cF _ _).2 ⟨u,h.pair_mem_product.2 ⟨inD,g.typed pg⟩,rfl⟩,
      (fn _ za).unique zy (interp.2 ⟨p,pg,yes⟩),p,pg,b,inD,P.forcesMem_of_entry ent (g.typed sg) (g.typed pg) ps,yes⟩

end Generic
end
end Cotorsion.GBC.ForcingOrder
