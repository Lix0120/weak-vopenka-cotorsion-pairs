import WvpCpc.GBC.RelationalCategoryAlgebra
import WvpCpc.GBC.GraphArrowFamilies

namespace Cotorsion.GBC.RelationalLanguage
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} (L : RelationalLanguage N)
noncomputable section

/-- Presheaves on the L-structures with injective homomorphisms. -/
structure Presheaf where
  obj : M → M
  obj_class : h.ClassMap obj
  pull : M → M → M
  pull_class : h.ClassMap (fun p => pull (h.first p) (h.second p))
  mem : ∀ {X Y f z}, L.Structure X → L.InjHom X Y f → r z (obj Y) → r (pull f z) (obj X)
  id : ∀ {X z}, L.Structure X → r z (obj X) → pull (h.identity (h.first X)) z=z
  comp : ∀ {X Y Z f g z}, L.InjHom X Y f → L.InjHom Y Z g → r z (obj Z) →
    pull f (pull g z)=pull (h.compose f g) z

namespace Presheaf

def terminal : L.Presheaf where
  obj _ := h.upair h.emptySet h.emptySet
  obj_class := h.classMap_const _
  pull _ z := z
  pull_class := h.classMap_second
  mem _ _ mz := mz
  id _ _ := rfl
  comp _ _ _ := rfl

def injections (H : M) : L.Presheaf where
  obj X := L.injections X H
  obj_class := L.injections_class h.classMap_id (h.classMap_const _)
  pull := h.compose
  pull_class := h.classMap_compose h.classMap_first h.classMap_second
  mem sx hf mz := (L.mem_injections).2 (hf.comp sx ((L.mem_injections).1 mz))
  id _ mz := Model.identity_compose_values ((L.mem_injections).1 mz).func
  comp hf hg mz := (Model.compose_assoc_values hf.func hg.func ((L.mem_injections).1 mz).func).symm

variable {L}

def stage (T : L.GenericReverseSystem) (a : M) : L.Presheaf where
  obj := T.presheaf a
  obj_class := T.presheaf_class (h.classMap_const _) h.classMap_id
  pull := GenericReverseSystem.pull (h:=h)
  pull_class := (h.classMap_second.comp h h.classMap_first).pair h
    (h.classMap_compose h.classMap_first (h.classMap_second.comp h h.classMap_second))
  mem sx hf mz := T.pull_mem sx hf.toHom hf.inj mz
  id _ mz := (congrArg (h.opair _) (Model.identity_compose_values (T.presheaf_parts mz).2.1.func)).trans (T.presheaf_pair mz).symm
  comp hf hg mz := by
    simp only [GenericReverseSystem.pull,h.first_pair,h.second_pair]
    exact congrArg (h.opair _) (Model.compose_assoc_values hf.func hg.func (T.presheaf_parts mz).2.1.func).symm

structure Hom (F G : L.Presheaf) where
  map : M → M → M
  internal : h.ClassMap (fun p => map (h.first p) (h.second p))
  mem : ∀ {X z}, L.Structure X → r z (F.obj X) → r (map X z) (G.obj X)
  naturality : ∀ {X Y f z}, L.InjHom X Y f → r z (F.obj Y) → map X (F.pull f z)=G.pull f (map Y z)

def augmentation (F : L.Presheaf) : Hom F (terminal L) where
  map _ _ := h.emptySet
  internal := h.classMap_const _
  mem _ _ := h.mem_upair.2 (Or.inl rfl)
  naturality _ _ := rfl

def inclusion (T : L.GenericReverseSystem) (a : M) : Hom (injections L (T.obj a)) (stage T a) where
  map _ z := h.opair a z
  internal := (h.classMap_const _).pair h h.classMap_second
  mem _ mz := T.mem_presheaf_pair.2 ⟨Or.inr rfl,((L.mem_injections).1 mz).toHom,fun _ => ((L.mem_injections).1 mz).inj⟩
  naturality _ _ := by simp only [stage,injections,GenericReverseSystem.pull,h.first_pair,h.second_pair]

end Presheaf
end
end Cotorsion.GBC.RelationalLanguage
