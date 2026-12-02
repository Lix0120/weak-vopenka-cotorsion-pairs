import WvpCpc.GBC.CoherentEndComposition

namespace Cotorsion.GBC.InternalModule.CoherentEnd
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
noncomputable section
variable {R : RingFields M} {G X Y Z : Fields M}

theorem phi_module (A : RightModule h R G) (B : RightModule h R X) :
    RightModule h (ring (h:=h) R G) (phi (h:=h) R G X) := by
  let E := endSet (h:=h) R G
  let H := homsOf (h:=h) R G X
  have ac {s f : M} (ms : r s E) (mf : r f H) : r (h.compose s f) H :=
    mem_homs.2 (Linear.compose h A (mem_homs.1 ms) (mem_homs.1 mf))
  have mu {s t : M} (ms : r s E) (mt : r t E) : r (h.compose s t) E :=
    mem_homs.2 (Linear.compose h A (mem_homs.1 ms) (mem_homs.1 mt))
  have sumH {f g : M} (mf : r f H) (mg : r g H) := mem_homs.2 (sumMap_linear A B (mem_homs.1 mf) (mem_homs.1 mg))
  have sumE {s t : M} (ms : r s E) (mt : r t E) := mem_homs.2 (sumMap_linear A A (mem_homs.1 ms) (mem_homs.1 mt))
  have fn : IsFunction r E (h.functions H H) (action (h:=h) E H) := by
    apply operation_func
    intro s ms f mf
    simpa only [h.first_pair,h.second_pair] using ac ms mf
  refine ⟨homs_additive A B,fn,?_,?_,?_,?_,?_,?_⟩
  · intro f mf
    exact (action_eq (mem_homs.2 (Linear.identity h G A)) mf).trans (Model.identity_compose_values (mem_homs.1 mf).func)
  · intro s ms t mt f mf
    exact (congrArg (fun a => h.bin (action (h:=h) E H) a f) (multiplication_eq mt ms)).trans
      ((action_eq (mu ms mt) mf).trans ((Model.compose_assoc_values (mem_homs.1 ms).func (mem_homs.1 mt).func (mem_homs.1 mf).func).trans
        ((action_eq ms (ac mt mf)).symm.trans (congrArg (h.bin (action (h:=h) E H) s) (action_eq mt mf).symm))))
  · intro s ms f mf g mg
    exact (congrArg (h.bin (action (h:=h) E H) s) (addition_eq mf mg)).trans
      ((action_eq ms (sumH mf mg)).trans ((comp_sum B (mem_homs.1 ms) (mem_homs.1 mf) (mem_homs.1 mg)).trans
        ((addition_eq (ac ms mf) (ac ms mg)).symm.trans (congrArg₂ (h.bin (addition (h:=h) (G 0) (X 2) H)) (action_eq ms mf).symm (action_eq ms mg).symm))))
  · intro s ms
    exact (action_eq ms (mem_homs.2 (zero_linear h A B))).trans (comp_zero A A B (mem_homs.1 ms))
  · intro s ms t mt f mf
    exact (congrArg (fun a => h.bin (action (h:=h) E H) a f) (addition_eq ms mt)).trans
      ((action_eq (sumE ms mt) mf).trans ((sum_comp A B (mem_homs.1 ms) (mem_homs.1 mt) (mem_homs.1 mf)).trans
        ((addition_eq (ac ms mf) (ac mt mf)).symm.trans (congrArg₂ (h.bin (addition (h:=h) (G 0) (X 2) H)) (action_eq ms mf).symm (action_eq mt mf).symm))))
  · intro f mf
    exact (action_eq (mem_homs.2 (zero_linear h A A)) mf).trans (zero_comp A A B (mem_homs.1 mf))

def post (R : RingFields M) (G X : Fields M) (e : M) :=
  h.table _ (h.classMap_compose h.classMap_second (h.classMap_const e)) h.emptySet (homsOf (h:=h) R G X)

theorem post_value {f e : M} (mf : Linear h (R 0) G X f) : h.value (post (h:=h) R G X e) f=h.compose f e := by
  simp only [post,h.table_val _ _ _ _ (mem_homs.2 mf),h.second_pair]

theorem post_linear (A : RightModule h R G) (B : RightModule h R X) (C : RightModule h R Y) {e : M} (E : Linear h (R 0) X Y e) :
    Linear h (ring (h:=h) R G 0) (phi (h:=h) R G X) (phi (h:=h) R G Y) (post (h:=h) R G X e) := by
  obtain ⟨_,ft,ev⟩ := h.table_function (h.classMap_compose h.classMap_second (h.classMap_const e)) h.emptySet (homsOf (h:=h) R G X)
  refine ⟨h.IsFunction_of_values ft (fun f mf=> ev f mf ▸ by simpa only [h.second_pair] using mem_homs.2 (Linear.compose h A (mem_homs.1 mf) E)),?_,?_⟩
  · intro f mf g mg
    have F := mem_homs.1 mf
    have K := mem_homs.1 mg
    have sf := sumMap_linear A B F K
    exact (congrArg (h.value (post (h:=h) R G X e)) (addition_eq mf mg)).trans
      ((post_value sf).trans ((sum_comp B C F K E).trans
        ((addition_eq (mem_homs.2 (Linear.compose h A F E)) (mem_homs.2 (Linear.compose h A K E))).symm.trans
          (congrArg₂ (h.bin (phi (h:=h) R G Y 2)) (post_value F).symm (post_value K).symm))))
  · intro s ms f mf
    have S := mem_homs.1 ms
    have F := mem_homs.1 mf
    exact (congrArg (h.value (post (h:=h) R G X e)) (action_eq ms mf)).trans
      ((post_value (Linear.compose h A S F)).trans ((Model.compose_assoc_values S.func F.func E.func).trans
        ((action_eq ms (mem_homs.2 (Linear.compose h A F E))).symm.trans (congrArg (h.bin (phi (h:=h) R G Y 3) s) (post_value F).symm))))

theorem post_id (A : RightModule h R G) (B : RightModule h R X) :
    post (h:=h) R G X (h.identity (X 0))=h.identity (homsOf (h:=h) R G X) := by
  apply h.function_ext (post_linear A B B (Linear.identity h X B)).func (h.identity_function _)
  exact fun f mf => (post_value (mem_homs.1 mf)).trans ((Model.compose_identity_values (mem_homs.1 mf).func).trans (h.identity_value mf).symm)

theorem post_comp (A : RightModule h R G) (B : RightModule h R X) (C : RightModule h R Y) (D : RightModule h R Z)
    {e k : M} (E : Linear h (R 0) X Y e) (K : Linear h (R 0) Y Z k) :
    post (h:=h) R G X (h.compose e k)=h.compose (post (h:=h) R G X e) (post (h:=h) R G Y k) := by
  apply h.function_ext (post_linear A B D (Linear.compose h B E K)).func (h.compose_function (post_linear A B C E).func (post_linear A C D K).func)
  intro f mf
  have F := mem_homs.1 mf
  rw [h.compose_value (post_linear A B C E).func mf,post_value F,post_value F,post_value (Linear.compose h A F E)]
  exact (Model.compose_assoc_values F.func E.func K.func).symm

end
end Cotorsion.GBC.InternalModule.CoherentEnd
