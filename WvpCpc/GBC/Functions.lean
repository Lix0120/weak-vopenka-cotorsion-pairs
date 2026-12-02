import WvpCpc.GBC.WeakVopenka

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
noncomputable section

/-- An identification of a type with all the elements of a material set. -/
structure SetPresentation (X : ZFSet.{u}) (A : Type u) where
  val : A ↪ ZFSet.{u}
  mem_iff : ∀ x, x ∈ X ↔ ∃ a, val a = x

namespace SetPresentation
variable {X Y : ZFSet.{u}} {A B : Type u} (P : SetPresentation X A) (Q : SetPresentation Y B)

def canonical (A : Type u) : SetPresentation (carrier A) A := ⟨⟨element,element_injective⟩,fun _ => mem_carrier⟩
def material (X : ZFSet.{u}) : SetPresentation X (Members X) :=
  ⟨memberVal X, fun _ => ⟨exists_memberVal,fun ⟨a,e⟩ => e ▸ memberVal_mem _ a⟩⟩

theorem val_mem (a : A) : P.val a ∈ X := (P.mem_iff _).2 ⟨a,rfl⟩

def encode (f : A → B) := graph P.val (Q.val ∘ f)

theorem app_encode (f : A → B) (a : A) : app (P.encode Q f) (P.val a) = Q.val (f a) :=
  app_graph P.val.injective a

theorem encode_isFunc (f : A → B) : ZFSet.IsFunc X Y (P.encode Q f) := by
  constructor
  · intro p hp
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hp
    exact ZFSet.pair_mem_prod.2 ⟨P.val_mem a,Q.val_mem _⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx
    refine ⟨Q.val (f a),graph_mem.2 ⟨a,rfl,rfl⟩,?_⟩
    intro b hb
    obtain ⟨a',e,rfl⟩ := graph_mem.1 hb
    rw [P.val.injective e]
    rfl

theorem encode_injective : Function.Injective (P.encode Q) := by
  intro f g h
  funext a
  apply Q.val.injective
  exact (P.app_encode Q f a).symm.trans ((congrArg (fun t => app t (P.val a)) h).trans (P.app_encode Q g a))

theorem encode_surjective (c : ZFSet.{u}) (hc : ZFSet.IsFunc X Y c) : ∃ f : A → B, P.encode Q f = c := by
  obtain ⟨hp,hf⟩ := hc
  have h (a : A) : ∃! b, ZFSet.pair (P.val a) (Q.val b) ∈ c := by
    obtain ⟨y,hy,hu⟩ := hf (P.val a) (P.val_mem a)
    obtain ⟨b,rfl⟩ := (Q.mem_iff y).1 (ZFSet.pair_mem_prod.1 (hp hy)).2
    exact ⟨b,hy,fun c hc => Q.val.injective (hu _ hc)⟩
  refine ⟨fun a => (h a).choose,ZFSet.ext fun z => ⟨?_,?_⟩⟩
  · intro hz
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.1 hz
    exact (h a).choose_spec.1
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.1 (hp hz)
    obtain ⟨a,rfl⟩ := (P.mem_iff _).1 hx
    obtain ⟨b,rfl⟩ := (Q.mem_iff _).1 hy
    exact graph_mem.2 ⟨a,rfl,congrArg Q.val ((h a).choose_spec.2 b hz).symm⟩

/-- The set-theoretic function space contains precisely the functions between the two carriers. -/
def funEquiv : (A → B) ≃ (ZFSet.funs X Y).toSet :=
  Equiv.ofBijective (fun f => ⟨P.encode Q f,ZFSet.mem_funs.2 (P.encode_isFunc Q f)⟩)
    ⟨fun _ _ e => P.encode_injective Q (congrArg Subtype.val e),fun ⟨c,hc⟩ => by
      obtain ⟨f,e⟩ := P.encode_surjective Q c (ZFSet.mem_funs.1 hc)
      exact ⟨f,Subtype.ext e⟩⟩

def functions : SetPresentation (ZFSet.funs X Y) (A → B) where
  val := ⟨P.encode Q,P.encode_injective Q⟩
  mem_iff c := ⟨fun h => P.encode_surjective Q c (ZFSet.mem_funs.1 h),fun ⟨f,e⟩ => e ▸ ZFSet.mem_funs.2 (P.encode_isFunc Q f)⟩

theorem binary_isFunc {A B C : Type u} (f : A → B → C) :
    ZFSet.IsFunc (carrier A) (ZFSet.funs (carrier B) (carrier C)) (binary f) :=
  (canonical A).encode_isFunc ((canonical B).functions (canonical C)) f

end SetPresentation
end
end Cotorsion.GBC
