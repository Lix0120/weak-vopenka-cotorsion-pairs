import WvpCpc.GBC.WVPFormula
import WvpCpc.GBC.ClassSystemContinuity

namespace Cotorsion.GBC
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section

private theorem graph_parts {g : M} (hg : IsGraph r g) : g = h.opair (h.first g) (h.second g) ∧ GraphOn r (h.first g) (h.second g) := by
  obtain ⟨v,e,ge,graph⟩ := hg
  rw [h.ordered_iff.1 ge]
  simpa using graph

namespace IsGraphHom

include h in
private theorem endpoints {X E a b : M} (g : GraphOn r X E) (e : GraphEntry r E a b) : r a X ∧ r b X := by
  obtain ⟨z,hz,pz⟩ := e
  obtain ⟨a',b',ha,hb,p⟩ := g z hz
  obtain ⟨e,f⟩ := h.opair_inj ((h.ordered_iff.1 pz).symm.trans (h.ordered_iff.1 p))
  exact ⟨e.symm ▸ ha,f.symm ▸ hb⟩

theorem values {X Y f : M} (F : IsGraphHom r X Y f) : IsFunction r (h.first X) (h.first Y) f ∧
    ∀ a b,GraphEntry r (h.second X) a b → r a (h.first X) → r b (h.first X) → GraphEntry r (h.second Y) (h.value f a) (h.value f b) := by
  obtain ⟨x,e,y,d,px,py,func,edges⟩ := F
  rw [h.ordered_iff.1 px,h.ordered_iff.1 py]
  simp only [h.first_pair,h.second_pair]
  exact ⟨func,fun _ _ xy ha hb => edges _ _ _ _ xy (h.entry_value func ha) (h.entry_value func hb)⟩

theorem of_values {X Y f : M} (gx : IsGraph r X) (gy : IsGraph r Y) (ff : IsFunction r (h.first X) (h.first Y) f)
    (edge : ∀ a b,GraphEntry r (h.second X) a b → r a (h.first X) → r b (h.first X) →
      GraphEntry r (h.second Y) (h.value f a) (h.value f b)) : IsGraphHom r X Y f := by
  obtain ⟨x,xe⟩ := graph_parts (h:=h) gx
  refine ⟨_,_,_,_,h.ordered_iff.2 x,h.ordered_iff.2 (graph_parts (h:=h) gy).1,ff,?_⟩
  intro a b t u xy at' bu
  obtain ⟨ha,hb⟩ := endpoints (h:=h) xe xy
  rw [← h.value_eq_of_entry ff ha at',← h.value_eq_of_entry ff hb bu]
  exact edge a b xy ha hb

theorem id (X : M) (hg : IsGraph r X) : IsGraphHom r X X (h.identity (h.first X)) :=
  of_values hg hg (h.identity_function _) (fun _ _ e ha hb => by simpa only [h.identity_value ha,h.identity_value hb] using e)

theorem comp {X Y Z f g : M} (gx : IsGraph r X) (gz : IsGraph r Z) (F : IsGraphHom r X Y f) (G : IsGraphHom r Y Z g) :
    IsGraphHom r X Z (h.compose f g) := by
  obtain ⟨ff,fe⟩ := F.values (h:=h)
  obtain ⟨gf,ge⟩ := G.values (h:=h)
  exact of_values gx gz (h.compose_function ff gf) (fun a b e ha hb => by
    rw [h.compose_value ff ha,h.compose_value ff hb]
    exact ge _ _ (fe _ _ e ha hb) (h.value_mem ff ha) (h.value_mem ff hb))

end IsGraphHom

/-- A class of graphs with a unique map down between ordinal stages and no map up. -/
structure ReverseGraphSystem (h : Model r classes) where
  obj : M → M
  arrow : M → M
  obj_class : h.ClassMap obj
  arrow_class : h.ClassMap arrow
  graph : ∀ i,OrdinalIn r i → IsGraph r (obj i)
  hom : ∀ i j,OrdinalIn r j → (r i j ∨ i = j) → IsGraphHom r (obj j) (obj i) (arrow (h.opair i j))
  unique : ∀ i j,OrdinalIn r i → OrdinalIn r j → ∀ f g, IsGraphHom r (obj j) (obj i) f → IsGraphHom r (obj j) (obj i) g → f = g
  no_up : ∀ i j,OrdinalIn r j → r i j → ∀ f, ¬IsGraphHom r (obj i) (obj j) f

namespace ReverseGraphSystem
variable (T : ReverseGraphSystem h)

abbrev map (i j : M) := T.arrow (h.opair i j)

theorem identity {i : M} (oi : OrdinalIn r i) : T.map i i = h.identity (h.first (T.obj i)) :=
  T.unique i i oi oi _ _ (T.hom i i oi (Or.inr rfl)) (IsGraphHom.id _ (T.graph _ oi))

theorem comp {i j k : M} (ok : OrdinalIn r k) (jk : r j k ∨ j = k) (ij : r i j ∨ i = j) :
    h.compose (T.map j k) (T.map i j) = T.map i k := by
  have oj := jk.elim (Model.ordinal_mem ok) (fun e => e.symm ▸ ok)
  have oi := ij.elim (Model.ordinal_mem oj) (fun e => e.symm ▸ oj)
  have ik : r i k ∨ i = k := jk.elim (fun e => Or.inl (ij.elim (ok.1 _ e _) (fun f => f.symm ▸ e))) (fun e => e ▸ ij)
  exact T.unique _ _ oi ok _ _ (IsGraphHom.comp (T.graph _ ok) (T.graph _ oi) (T.hom _ _ ok jk) (T.hom _ _ oj ij)) (T.hom _ _ ok ik)

include h in
private theorem graph_of_rel {D : Set M} (rd : IsReverseOrdinalDiagram r D) {a g : M} (ag : Rel r D a g) :
    OrdinalIn r a ∧ IsGraph r g := by
  obtain ⟨p,hp,ep⟩ := ag
  obtain ⟨x,y,ox,gy,p'⟩ := rd.1 p hp
  obtain ⟨e,f⟩ := h.opair_inj ((h.ordered_iff.1 ep).symm.trans (h.ordered_iff.1 p'))
  exact ⟨e.symm ▸ ox,f.symm ▸ gy⟩

/-- The class of the descending arrows is obtained by elementary comprehension and class choice. -/
theorem of_not_wvp (n : ¬ModelWVP r classes) : Nonempty (ReverseGraphSystem h) := by
  classical
  obtain ⟨D,hD,rd⟩ := not_not.1 n
  let obj := h.classValue D
  have ob (a) (oa : OrdinalIn r a) : Rel r D a (obj a) := h.classValue_rel (rd.2.1 a oa).exists
  have co : h.ClassMap obj := h.classMap_classValue hD (fun a _ _ x y => (rd.2.1 a (graph_of_rel (h:=h) rd x).1).unique x y)
  let A := {z | ∃ t f, z = h.opair t f ∧ ∃ i j X Y, t = h.opair i j ∧ Rel r D i X ∧ Rel r D j Y ∧ IsGraphHom r Y X f}
  have cA : A ∈ classes := by
    let v := Expr.var (A:=ℕ)
    let φ : SetFormula 1 := .ex 2 (.ex 3 (.ex 4 (.ex 5 ((SetFormula.eq (v 0) (.pair (v 2) (v 3))).conj
      ((SetFormula.pred 0 (.pair (v 2) (v 4))).conj ((SetFormula.pred 0 (.pair (v 3) (v 5))).conj
        (GraphFormula.hom.call [v 5,v 4,v 1])))))))
    let σ : ℕ → Expr (Fin 2) := fun i => .var (if i=0 then 1 else 0)
    apply h.graph_of_formula φ (fun _ => D) (fun _ => hD) σ Fin.elim0
    intro t f
    simp [φ,v,σ,SetFormula.interpret,SetFormula.interpret_call,SetTerm.interpret,Function.update,h.rel_iff]
  have rel (t f : M) : Rel r A t f ↔ ∃ i j X Y, t = h.opair i j ∧ Rel r D i X ∧ Rel r D j Y ∧ IsGraphHom r Y X f := by
    rw [h.rel_iff]
    exact ⟨fun ⟨_,_,e,c⟩ => (h.opair_inj e).1.symm ▸ (h.opair_inj e).2.symm ▸ c, fun c => ⟨t,f,rfl,c⟩⟩
  obtain ⟨f,cf,hf⟩ := h.choiceMap cA
  refine ⟨⟨obj,f,co,cf,fun i oi => (graph_of_rel (h:=h) rd (ob i oi)).2,?_,?_,?_⟩⟩
  · intro i j oj ij
    have oi := ij.elim (Model.ordinal_mem oj) (fun e => e.symm ▸ oj)
    obtain ⟨g,hg⟩ := ((rd.2.2 i j _ _ (ob i oi) (ob j oj)).1).1 ij
    obtain ⟨a,b,X,Y,p,ax,by',gh⟩ := (rel _ _).1 (hf _ ⟨g,(rel _ _).2 ⟨i,j,obj i,obj j,rfl,ob i oi,ob j oj,hg⟩⟩)
    obtain ⟨rfl,rfl⟩ := h.opair_inj p
    exact (rd.2.1 _ oi).unique ax (ob _ oi) ▸ (rd.2.1 _ oj).unique by' (ob _ oj) ▸ gh
  · intro i j oi oj
    exact (rd.2.2 i j _ _ (ob i oi) (ob j oj)).2
  · intro i j oj ij f hf
    have oi := Model.ordinal_mem oj ij
    rcases ((rd.2.2 j i _ _ (ob j oj) (ob i oi)).1).2 ⟨f,hf⟩ with e|e
    · exact h.mem_irrefl j (oj.1 _ ij _ e)
    · exact h.mem_irrefl j (e ▸ ij)

end ReverseGraphSystem
end
end Cotorsion.GBC
