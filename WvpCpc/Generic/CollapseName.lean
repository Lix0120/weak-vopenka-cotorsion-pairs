import WvpCpc.Generic.HomName

namespace Cotorsion
open CategoryTheory Set Function
universe u v
noncomputable section

namespace RelStructure
variable {S : Type v} {a : S → ℕ}

def induced (X : RelStructure.{u} a) (s : Set X.Carrier) : RelStructure.{u} a :=
  ⟨s,fun r t => X.rel r (Subtype.val ∘ t)⟩

def inclusion {X : RelStructure.{u} a} {s t : Set X.Carrier} (h : s ⊆ t) :
    X.induced s ⟶ X.induced t := ⟨fun x => ⟨x.val,h x.prop⟩,fun _ _ hr => hr⟩

end RelStructure

namespace Generic
variable {S : Type v} {a : S → ℕ}

structure Collapse (X : Type u) where
  val : List X

namespace Collapse
variable {V : Type u}

instance : Preorder (Collapse V) where
  le p q := ∃ t, p.val = t ++ q.val
  le_refl _ := ⟨[],rfl⟩
  le_trans _ _ _ := fun ⟨t,ht⟩ ⟨s,hs⟩ => ⟨t ++ s,by rw [ht,hs,List.append_assoc]⟩

instance : Nonempty (Collapse V) := ⟨⟨[]⟩⟩

end Collapse

/-- The partial maps at the finite conditions of the collapse of the ground carrier. -/
structure PartialMaps (X Y : RelStructure.{u} a) where
  dom : List X.Carrier → Set X.Carrier
  grow : ∀ v l, dom l ⊆ dom (v :: l)
  covers : ∀ v l, v ∈ dom (v :: l)
  localHom : ∀ l, X.induced (dom l) ⟶ Y
  coherent : ∀ v l, RelStructure.inclusion (grow v l) ≫ localHom (v :: l) = localHom l

namespace PartialMaps
variable {X Y : RelStructure.{u} a} (F : PartialMaps X Y)

def name : HomName (Collapse X.Carrier) X Y where
  decides p x y := ∃ h : x ∈ F.dom p.val, (F.localHom p.val).toFun ⟨x,h⟩ = y
  mono := by
    rintro p q x y ⟨t,ht⟩ ⟨hx,eqn⟩
    rw [ht]
    clear ht
    induction t with
    | nil => exact ⟨hx,eqn⟩
    | cons v t ih =>
      obtain ⟨h,e⟩ := ih
      exact ⟨F.grow _ _ h,(congrArg (fun g : X.induced (F.dom (t ++ p.val)) ⟶ Y => g.toFun ⟨x,h⟩)
        (F.coherent v (t ++ p.val))).trans e⟩
  exists_value p x := ⟨⟨x::p.val⟩,⟨[x],rfl⟩,(F.localHom _).toFun ⟨x,F.covers _ _⟩,F.covers _ _,rfl⟩
  functional := by rintro _ _ _ _ ⟨_,rfl⟩ ⟨_,e⟩; exact e
  preserve := by
    intro p r x y h e
    choose hx he using e
    let x' (i : Fin (a r)) : F.dom p.val := ⟨x i,hx i⟩
    have hy : (F.localHom p.val).toFun ∘ x' = y := funext he
    exact hy ▸ (F.localHom p.val).preserve r x' h

theorem decides (l : List X.Carrier) {x : X.Carrier} (hx : x ∈ F.dom l) :
    F.name.decides ⟨l⟩ x ((F.localHom l).toFun ⟨x,hx⟩) := ⟨hx,rfl⟩

theorem injective_ground (f : X ⟶ Y) (hf : ∀ p x y, F.name.decides p x y → y = f.toFun x)
    (inj : ∀ l, Injective (F.localHom l).toFun) : Injective f.toFun := by
  intro x y e
  let l := x :: y :: []
  have hx : x ∈ F.dom l := F.covers _ _
  have hy : y ∈ F.dom l := F.grow _ _ (F.covers _ _)
  have he := (hf _ _ _ (F.decides l hx)).trans (e.trans (hf _ _ _ (F.decides l hy)).symm)
  exact congrArg Subtype.val (inj l he)

end PartialMaps
end Generic
end
end Cotorsion
