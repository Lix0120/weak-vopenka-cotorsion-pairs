import WvpCpc.Reflection.Relational

namespace Cotorsion.RelStructure

open CategoryTheory
universe u
variable {S : Type} {arity : S → ℕ}

abbrev Tuple (X : RelStructure.{u} arity) (s : S) := {t : Fin (arity s) → X.Carrier // X.rel s t}

inductive IncidenceVertex (X : RelStructure.{u} arity) : Type u
  | point (x : X.Carrier)
  | tuple (s : S) (t : X.Tuple s)
  | slot (s : S) (t : X.Tuple s) (i : Fin (arity s))

inductive IncidenceEdge (X : RelStructure.{u} arity) : IncidenceVertex X → IncidenceVertex X → Prop
  | tupleSlot (s : S) (t : X.Tuple s) (i : Fin (arity s)) : IncidenceEdge X (.tuple s t) (.slot s t i)
  | slotPoint (s : S) (t : X.Tuple s) (i : Fin (arity s)) : IncidenceEdge X (.slot s t i) (.point (t.val i))

private def tag {X : RelStructure.{u} arity} : IncidenceVertex X → Unit ⊕ (S ⊕ ℕ)
  | .point _ => .inl ()
  | .tuple s _ => .inr (.inl s)
  | .slot _ _ i => .inr (.inr i.val)

private noncomputable def colorCode (S : Type) [Countable S] := (Countable.exists_injective_nat (Unit ⊕ (S ⊕ ℕ))).choose

private theorem colorCode_injective [Countable S] : Function.Injective (colorCode S) :=
  (Countable.exists_injective_nat _).choose_spec

private def depth {X : RelStructure.{u} arity} : IncidenceVertex X → Fin 3
  | .point _ => 2
  | .tuple _ _ => 0
  | .slot _ _ _ => 1

private noncomputable def diagram [Countable S] (X : RelStructure.{u} arity) : ColoredGraph.{u} :=
  ⟨IncidenceVertex X,IncidenceEdge X,fun v => colorCode S (tag v),depth,fun h => by cases h <;> simp only [depth] <;> decide⟩

private def mapTuple {X Y : RelStructure.{u} arity} (f : Hom X Y) {s : S} (t : X.Tuple s) : Y.Tuple s :=
  ⟨f.toFun ∘ t.val,f.preserve s t.val t.prop⟩

private def mapVertex {X Y : RelStructure.{u} arity} (f : Hom X Y) : IncidenceVertex X → IncidenceVertex Y
  | .point x => .point (f.toFun x)
  | .tuple s t => .tuple s (mapTuple f t)
  | .slot s t i => .slot s (mapTuple f t) i

noncomputable def incidence [Countable S] (arity : S → ℕ) : RelStructure.{u} arity ⥤ ColoredGraph.{u} where
  obj := diagram
  map f := ⟨mapVertex f,fun h => by cases h with
    | tupleSlot s t i => exact .tupleSlot s (mapTuple f t) i
    | slotPoint s t i => exact .slotPoint s (mapTuple f t) i, fun v => by cases v <;> rfl⟩
  map_id _ := ColoredGraph.Hom.ext (by intro v; cases v <;> rfl)
  map_comp _ _ := ColoredGraph.Hom.ext (by intro v; cases v <;> rfl)

private theorem point_shape {X : RelStructure.{u} arity} (v : IncidenceVertex X) (h : tag v = .inl ()) :
    ∃ x, v = .point x := by cases v <;> simp_all [tag]

private theorem tuple_shape {X : RelStructure.{u} arity} (v : IncidenceVertex X) (s : S) (h : tag v = .inr (.inl s)) :
    ∃ t : X.Tuple s, v = .tuple s t := by
  cases v with
  | point x => contradiction
  | tuple r t => obtain rfl := Sum.inl.inj (Sum.inr.inj h); exact ⟨t,rfl⟩
  | slot r t i => simp [tag] at h

private theorem target_slot {X : RelStructure.{u} arity} {s : S} {t : X.Tuple s} {v : IncidenceVertex X}
    (h : IncidenceEdge X (.tuple s t) v) : ∃ i, v = .slot s t i := by cases h; exact ⟨_,rfl⟩

private theorem target_point {X : RelStructure.{u} arity} {s : S} {t : X.Tuple s} {i : Fin (arity s)} {v : IncidenceVertex X}
    (h : IncidenceEdge X (.slot s t i) v) : v = .point (t.val i) := by cases h; rfl

instance [Countable S] : (incidence.{u} arity).Full where
  map_surjective {X Y} h := by
    let H : ColoredGraph.Hom (diagram X) (diagram Y) := h
    let g : IncidenceVertex X → IncidenceVertex Y := H.toFun
    have tag_eq (v : IncidenceVertex X) : tag (g v) = tag v := colorCode_injective (H.map_color v)
    have hp (x : X.Carrier) := point_shape (g (.point x)) (tag_eq (.point x))
    let f (x : X.Carrier) := (hp x).choose
    have fp (x : X.Carrier) : g (.point x) = .point (f x) := (hp x).choose_spec
    have ht (s : S) (t : X.Tuple s) := tuple_shape (g (.tuple s t)) s (tag_eq (.tuple s t))
    let T (s : S) (t : X.Tuple s) := (ht s t).choose
    have ft (s : S) (t : X.Tuple s) : g (.tuple s t) = .tuple s (T s t) := (ht s t).choose_spec
    have fs (s : S) (t : X.Tuple s) (i : Fin (arity s)) : g (.slot s t i) = .slot s (T s t) i := by
      have he : IncidenceEdge Y (g (.tuple s t)) (g (.slot s t i)) := H.map_rel (IncidenceEdge.tupleSlot s t i)
      rw [ft] at he
      obtain ⟨j,hj⟩ := target_slot he
      have e := tag_eq (.slot s t i)
      rw [hj] at e
      exact (Fin.ext (Sum.inr.inj (Sum.inr.inj e))) ▸ hj
    have eqn (s : S) (t : X.Tuple s) (i : Fin (arity s)) : f (t.val i) = (T s t).val i := by
      have he : IncidenceEdge Y (g (.slot s t i)) (g (.point (t.val i))) := H.map_rel (IncidenceEdge.slotPoint s t i)
      rw [fs,fp] at he
      exact IncidenceVertex.point.inj (target_point he)
    let F : Hom X Y := ⟨f,fun s t h => by
      have e : f ∘ t = (T s ⟨t,h⟩).val := funext (eqn s ⟨t,h⟩)
      exact e ▸ (T s ⟨t,h⟩).prop⟩
    have et (s : S) (t : X.Tuple s) : mapTuple F t = T s t := Subtype.ext (funext (eqn s t))
    refine ⟨F,ColoredGraph.Hom.ext (fun v => ?_)⟩
    change mapVertex F v = g v
    cases v with
    | point x => exact (fp x).symm
    | tuple s t => rw [mapVertex,ft,et]
    | slot s t i => rw [mapVertex,fs,et]

instance [Countable S] : (incidence.{u} arity).Faithful where
  map_injective {X Y _ _} h := Hom.ext fun x =>
    IncidenceVertex.point.inj (congrArg (fun k : ColoredGraph.Hom (diagram X) (diagram Y) => k.toFun (.point x)) h)

end Cotorsion.RelStructure
