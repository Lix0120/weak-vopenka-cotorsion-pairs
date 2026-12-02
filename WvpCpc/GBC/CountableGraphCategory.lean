import WvpCpc.GBC.GraphHomSets
import WvpCpc.GBC.GraphSize

namespace Cotorsion.GBC.BoundedGraph
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

include h in
private theorem graph_class : {X | IsGraph r X} ∈ classes := by
  have c := h.formula_class (GraphFormula.graph (k:=0)) (K:=Fin.elim0) (fun i => i.elim0) (fun _ : Fin 1 => id) (fun _ => h.classMap_id)
  simpa using c

def objects (I : M) := (h.separation _ (graph_class h) (graphsOnSubsets h I)).choose

theorem mem_objects {I X : M} : r X (objects h I) ↔ r X (graphsOnSubsets h I) ∧ IsGraph r X :=
  (h.separation _ (graph_class h) _).choose_spec X

theorem vertices {I X : M} (m : r X (objects h I)) : SubsetOf r (h.first X) I := by
  obtain ⟨v,hv,e,_,x⟩ := h.mem_product.1 ((mem_objects h).1 m).1
  simpa [x] using (h.mem_powerSet _ _).1 hv

def tag (X Y f : M) := h.opair X (h.opair Y f)
def source (t : M) := h.first t
def target (t : M) := h.first (h.second t)
def arrow (t : M) := h.second (h.second t)

@[simp] theorem source_tag (X Y f : M) : source h (tag h X Y f)=X := by simp [source,tag]
@[simp] theorem target_tag (X Y f : M) : target h (tag h X Y f)=Y := by simp [target,tag]
@[simp] theorem arrow_tag (X Y f : M) : arrow h (tag h X Y f)=f := by simp [arrow,tag]

private theorem hom_class : {t | r (arrow h t) (graphHoms h (source h t) (target h t))} ∈ classes :=
  (h.classMap_second.comp h h.classMap_second).membership h
    (classMap_graphHoms h h.classMap_first (h.classMap_second.comp h h.classMap_first))

def arrowBound (I : M) := h.product (objects h I) (h.product (objects h I) (h.powerSet (h.product I I)))

def arrows (I : M) := (h.separation _ (hom_class h) (arrowBound h I)).choose

theorem arrows_subset (I : M) : SubsetOf r (arrows h I) (arrowBound h I) :=
  fun t ht => (((h.separation _ (hom_class h) (arrowBound h I)).choose_spec t).1 ht).1

theorem mem_arrows {I t : M} : r t (arrows h I) ↔ ∃ X, r X (objects h I) ∧ ∃ Y, r Y (objects h I) ∧
    ∃ f, IsGraphHom r X Y f ∧ t=tag h X Y f := by
  have spec := (h.separation _ (hom_class h) (arrowBound h I)).choose_spec t
  constructor
  · intro ta
    obtain ⟨u,g⟩ := (spec).1 ta
    obtain ⟨X,hX,z,hz,rfl⟩ := h.mem_product.1 u
    obtain ⟨Y,hY,f,_,rfl⟩ := h.mem_product.1 hz
    exact ⟨X,hX,Y,hY,f,by simpa [arrow,source,target] using g,rfl⟩
  · rintro ⟨X,hX,Y,hY,f,g,rfl⟩
    apply spec.2
    have fb : SubsetOf r f (h.product I I) := by
      intro e he
      obtain ⟨a,b,ha,hb,p⟩ := (g.values (h:=h)).1.1 _ he
      exact (h.ordered_iff.1 p) ▸ h.pair_mem_product.2 ⟨vertices h hX a ha,vertices h hY b hb⟩
    exact ⟨h.pair_mem_product.2 ⟨hX,h.pair_mem_product.2 ⟨hY,(h.mem_powerSet _ _).2 fb⟩⟩,by
      change r (arrow h (tag h X Y f)) (graphHoms h (source h (tag h X Y f)) (target h (tag h X Y f)))
      simpa using g⟩

@[simp] theorem tag_mem {I X Y f : M} : r (tag h X Y f) (arrows h I) ↔ r X (objects h I) ∧ r Y (objects h I) ∧ IsGraphHom r X Y f := by
  rw [mem_arrows h (I:=I) (t:=tag h X Y f)]
  constructor
  · rintro ⟨U,hu,V,hv,g,hg,e⟩
    obtain ⟨rfl,uv⟩ := h.opair_inj e
    obtain ⟨rfl,rfl⟩ := h.opair_inj uv
    exact ⟨hu,hv,hg⟩
  · rintro ⟨hx,hy,f⟩
    exact ⟨X,hx,Y,hy,_,f,rfl⟩

def identity (X : M) := tag h X X (h.identity (h.first X))
def comp (s t : M) := tag h (source h s) (target h t) (h.compose (arrow h s) (arrow h t))

theorem identity_class : h.ClassMap (identity h) :=
  h.classMap_id.pair h (h.classMap_id.pair h (h.classMap_first.comp h h.classMap_identity))

theorem comp_class : h.ClassMap (fun st => comp h (h.first st) (h.second st)) :=
  (h.classMap_first.comp h h.classMap_first).pair h
    (((h.classMap_second.comp h h.classMap_second).comp h h.classMap_first).pair h
      (h.classMap_compose ((h.classMap_first.comp h h.classMap_second).comp h h.classMap_second)
        ((h.classMap_second.comp h h.classMap_second).comp h h.classMap_second)))

theorem identity_mem {I X : M} (hx : r X (objects h I)) : r (identity h X) (arrows h I) :=
  (tag_mem h).2 ⟨hx,hx,IsGraphHom.id _ ((mem_objects h).1 hx).2⟩

theorem comp_mem {I s t : M} (hs : r s (arrows h I)) (ht : r t (arrows h I)) (e : target h s=source h t) : r (comp h s t) (arrows h I) := by
  obtain ⟨X,hx,Y,_,f,hf,rfl⟩ := (mem_arrows h).1 hs
  obtain ⟨Y',_,Z,hz,g,hg,rfl⟩ := (mem_arrows h).1 ht
  simp only [target_tag,source_tag] at e
  obtain rfl := e
  simp only [comp,source_tag,target_tag,arrow_tag,tag_mem]
  exact ⟨hx,hz,IsGraphHom.comp ((mem_objects h).1 hx).2 ((mem_objects h).1 hz).2 hf hg⟩

theorem id_comp {I t : M} (ht : r t (arrows h I)) : comp h (identity h (source h t)) t=t := by
  obtain ⟨X,_,Y,_,f,hf,rfl⟩ := (mem_arrows h).1 ht
  simp only [comp,identity,source_tag,arrow_tag,target_tag]
  exact congrArg (tag h X Y) (h.function_ext (h.compose_function (h.identity_function _) (hf.values (h:=h)).1) (hf.values (h:=h)).1
    (fun x hx => by rw [h.compose_value (h.identity_function _) hx,h.identity_value hx]))

theorem comp_id {I t : M} (ht : r t (arrows h I)) : comp h t (identity h (target h t))=t := by
  obtain ⟨X,_,Y,_,f,hf,rfl⟩ := (mem_arrows h).1 ht
  simp only [comp,identity,source_tag,arrow_tag,target_tag]
  exact congrArg (tag h X Y) (h.function_ext (h.compose_function (hf.values (h:=h)).1 (h.identity_function _)) (hf.values (h:=h)).1
    (fun x hx => (h.compose_value (hf.values (h:=h)).1 hx).trans (h.identity_value (h.value_mem (hf.values (h:=h)).1 hx))))

theorem comp_assoc {I s t u : M} (hs : r s (arrows h I)) (ht : r t (arrows h I)) (hu : r u (arrows h I))
    (e : target h s=source h t) (d : target h t=source h u) : comp h (comp h s t) u=comp h s (comp h t u) := by
  obtain ⟨X,_,Y,_,f,hf,rfl⟩ := (mem_arrows h).1 hs
  obtain ⟨Y',_,Z,_,g,hg,rfl⟩ := (mem_arrows h).1 ht
  obtain ⟨Z',_,W,_,k,hk,rfl⟩ := (mem_arrows h).1 hu
  simp only [target_tag,source_tag] at e d
  subst Y'
  subst Z'
  simp only [comp,source_tag,arrow_tag,target_tag]
  have F := (hf.values (h:=h)).1
  have G := (hg.values (h:=h)).1
  have K := (hk.values (h:=h)).1
  apply congrArg (tag h X W)
  exact h.function_ext (h.compose_function (h.compose_function F G) K) (h.compose_function F (h.compose_function G K)) (fun x hx => by
    rw [h.compose_value (h.compose_function F G) hx,h.compose_value F hx,h.compose_value F hx,h.compose_value G (h.value_mem F hx)])

theorem countable_isomorphic (N : NaturalNumbers h) {X f : M} (gx : IsGraph r X) (i : Injection h (h.first X) N.set f) :
    ∃ Y, r Y (objects h N.set) ∧ ∃ p q, IsGraphHom r X Y p ∧ IsGraphHom r Y X q ∧
      h.compose p q=h.identity (h.first X) ∧ h.compose q p=h.identity (h.first Y) := by
  obtain ⟨Y,y,gy,p,q,hp,hq,left,right⟩ := graph_on_subset h gx i
  have F := (hp.values (h:=h)).1
  have G := (hq.values (h:=h)).1
  exact ⟨Y,(mem_objects h).2 ⟨y,gy⟩,p,q,hp,hq,
    h.function_ext (h.compose_function F G) (h.identity_function _) (fun x hx => (h.compose_value F hx).trans ((left x hx).trans (h.identity_value hx).symm)),
    h.function_ext (h.compose_function G F) (h.identity_function _) (fun x hx => (h.compose_value G hx).trans ((right x hx).trans (h.identity_value hx).symm))⟩

end
end Cotorsion.GBC.BoundedGraph
