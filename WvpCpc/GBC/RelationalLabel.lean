import WvpCpc.GBC.RelationalAffineGame
import WvpCpc.GBC.RelationalCollapseThread

namespace Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
open Wilson InternalModule BoundedGraph
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h}
variable {L : RelationalLanguage N} {T : L.GenericReverseSystem} {κ a : M} (P : T.ChartAt κ)
local notation "F" => Presheaf.stage T a
local notation "z" => T.distinguished a P.stage
noncomputable section

def inducedLabel (U x : M) := pull (h:=h) (P.back U) x
theorem inducedLabel_class {U x : M → M} (cu : h.ClassMap U) (cx : h.ClassMap x) : h.ClassMap (fun p => P.inducedLabel (U p) (x p)) :=
  (cx.comp h h.classMap_first).pair h (h.classMap_compose (cu.comp h P.back_class) (cx.comp h h.classMap_second))

theorem label_mem {U x : M} (hu : r U P.stages) (mx : r x ((F).obj (P.rep U))) :
    r (P.inducedLabel U x) (T.presheaf a (L.induced P.H U)) :=
  (F).mem (L.induced_structure _ _) (P.spec hu).back_hom mx

theorem label_inj {U x y : M} (hu : r U P.stages) (mx : r x ((F).obj (P.rep U))) (my : r y ((F).obj (P.rep U)))
    (e : P.inducedLabel U x=P.inducedLabel U y) : x=y := by
  have ch := P.spec hu
  have back (w : M) (mw : r w ((F).obj (P.rep U))) : (F).pull (P.inc U) (P.inducedLabel U w)=w := by
    have fwd : L.InjHom (P.rep U) (L.induced P.H U) (P.inc U) :=
      ⟨ch.forward,ch.forward.func,fun _ m₁ _ m₂ eq => (ch.left_value m₁).symm.trans ((congrArg (h.value (P.back U)) eq).trans (ch.left_value m₂))⟩
    have eq := (F).comp fwd ch.back_hom mw
    exact eq.trans (ch.left ▸ (F).id (P.C.valid _ ch.member) mw)
  exact (back _ mx).symm.trans ((congrArg ((F).pull (P.inc U)) e).trans (back _ my))

theorem label_base {U : M} (oa : OrdinalIn r a) (hu : r U P.stages) :
    P.inducedLabel U (P.baseValue F z U)=restrictElement (h:=h) U z := by
  have ff := (T.presheaf_parts (T.distinguished_mem oa P.ord)).2.1.func
  have ch := P.spec hu
  have sub := ((mem_smallSubsets h).1 hu).1
  have inH := (P.inc_hom hu).func
  change h.opair _ _=h.opair _ _
  simp only [baseValue,Presheaf.stage,pull,h.first_pair,h.second_pair]
  apply congrArg (h.opair (h.first z))
  apply h.function_ext (h.compose_function ch.back_func (h.compose_function inH ff)) (h.restrict_function (fun t mt => h.value_mem ff (sub t mt)))
  intro x mx
  rw [h.compose_value ch.back_func mx,h.compose_value inH (h.value_mem ch.back_func mx),ch.right_value mx,h.restrict_value _ mx]

theorem label_res {U V x : M} (mu : r U P.stages) (mv : r V P.stages) (uv : SubsetOf r U V)
    (mx : r x ((F).obj (P.rep V))) : P.inducedLabel U (P.point F U V x) = restrictElement (h:=h) U (P.inducedLabel V x) := by
  have ff := (T.presheaf_parts mx).2.1.func
  have u := P.spec mu
  have v := P.spec mv
  have iV := Model.IsFunction_mono u.forward_func uv
  have rs := (P.res_hom mu mv uv).func
  change h.opair _ _=h.opair _ _
  simp only [point,Presheaf.stage,pull,inducedLabel,h.first_pair,h.second_pair]
  apply congrArg (h.opair (h.first x))
  apply h.function_ext (h.compose_function u.back_func (h.compose_function rs ff)) (h.restrict_function (fun t mt => h.value_mem (h.compose_function v.back_func ff) (uv t mt)))
  intro y my
  have eq : h.value (P.res U V) (h.value (P.back U) y) = h.value (P.back V) y :=
    (h.compose_value iV (h.value_mem u.back_func my)).trans (congrArg (h.value (P.back V)) (u.right_value my))
  rw [h.compose_value u.back_func my,h.compose_value rs (h.value_mem u.back_func my),eq,h.restrict_value _ my,h.compose_value v.back_func (uv _ my)]

include P in
theorem no_nonbase_thread (oa : OrdinalIn r a)
    (inc : ∀ j, OrdinalIn r j → ∀ i, r i j → ∀ f, ¬ Injection h (h.first (T.obj j)) (h.first (T.obj i)) f)
    {s l : M → M} (cs : h.ClassMap s) (cl : h.ClassMap l)
    (ms : ∀ p, r p (N.words (h.first P.H)) → r (s p) P.stages)
    (ml : ∀ p, r p (N.words (h.first P.H)) → r (l p) (P.reducedBasis F z (s p)))
    (cv : ∀ p, r p (N.words (h.first P.H)) → SubsetOf r (h.range p) (s p))
    (ex : ∀ p, r p (N.words (h.first P.H)) → ∀ q, r q (N.words (h.first P.H)) → SubsetOf r p q →
      SubsetOf r (s p) (s q) ∧ P.point F (s p) (s q) (l q)=l p) : False := by
  let label (p : M) := P.inducedLabel (s p) (l p)
  have m {p : M} (mp : r p (N.words (h.first P.H))) := (P.mem_reducedBasis F).1 (ml p mp)
  have e := T.collapse_thread_eq oa P.ord inc cs (P.inducedLabel_class cs cl)
    (fun _ mp => ((mem_smallSubsets h).1 (ms _ mp)).1) (fun p mp => P.label_mem (ms p mp) (m mp).1) cv
    (fun p mp q mq pq => by
      obtain ⟨uv,eqn⟩ := ex p mp q mq pq
      exact ⟨uv,(congrArg (P.inducedLabel (s p)) eqn.symm).trans (P.label_res (ms p mp) (ms q mq) uv (m mq).1)⟩)
  have me := N.empty_word (h.first P.H)
  exact (m me).2 (P.label_inj (ms _ me) (m me).1 (P.baseValue_mem F (T.distinguished_mem oa P.ord) (ms _ me))
    ((e _ me).trans (P.label_base oa (ms _ me)).symm))

end
end Cotorsion.GBC.RelationalLanguage.GenericReverseSystem.ChartAt
