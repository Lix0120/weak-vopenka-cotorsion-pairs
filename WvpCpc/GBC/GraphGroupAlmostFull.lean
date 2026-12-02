import WvpCpc.GBC.GraphGroupHom

namespace Cotorsion.GBC.BoundedGraph.GroupRepresentation
open Wilson InternalModule InternalPadic
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} {N : NaturalNumbers h} (P : GroupRepresentation N)
variable {X Y f g t : M}
noncomputable section

theorem representative_map (hx : r X (objects h N.set)) (hy : r Y (objects h N.set)) (hf : IsGraphHom r X Y f) :
    P.representative hx hy (P.map_linear hx hy hf)=generator (Coefficients.integer N) N.set (tag h X Y f) ((tag_mem h).2 ⟨hx,hy,hf⟩) := by
  let d := tag h X Y f
  have hd : r d (arrows h N.set) := (tag_mem h).2 ⟨hx,hy,hf⟩
  apply P.act_inj
  rw [P.act_representative]
  apply h.function_ext (P.extend_linear hx hy (P.map_linear hx hy hf)).func (P.endo_linear hd).func
  intro x hm
  have ix : r (h.value (P.endo (identity h X)) x) (P.space X) := h.mem_image.2 ⟨x,hm,rfl⟩
  have e := (P.eval_comp (identity_mem h hx) hd (by simp [identity,d]) hm).symm
  have d₀ : comp h (identity h X) d=d := by simpa only [d,source_tag] using id_comp h hd
  exact (P.extend_value hx _ x hm).trans ((P.mapCode_val ix).trans (e.trans (congrArg (fun z=>h.value (P.endo z) x) d₀)))

theorem representative_add (hx : r X (objects h N.set)) (hy : r Y (objects h N.set))
    (F : P.Linear (X:=X) (Y:=Y) f) (G : P.Linear (X:=X) (Y:=Y) g) (T : P.Linear (X:=X) (Y:=Y) t)
    (eq : ∀ x, r x (P.space X) → h.value t x=h.bin (P.obj Y 2) (h.value f x) (h.value g x)) :
    P.representative hx hy T=P.representative hx hy F+P.representative hx hy G := by
  let a := P.representative hx hy F
  let b := P.representative hx hy G
  apply P.act_inj
  apply h.function_ext (P.act_end _).func (P.act_end _).func
  intro x mx
  let z := h.value (P.endo (identity h X)) x
  have mz : r z (P.space X) := h.mem_image.2 ⟨x,mx,rfl⟩
  have ev {d : M} (J : P.Linear (X:=X) (Y:=Y) d) : h.value (P.act (P.representative hx hy J)) x=h.value d z :=
    (congrArg (h.value · x) (P.act_representative hx hy J)).trans (P.extend_value hx d x mx)
  have ar := P.ring.add a b x mx
  change h.value (P.act (a+b)) x=h.bin (P.D.moduleFields 2) (h.value (P.act a) x) (h.value (P.act b) x) at ar
  have fm : r (h.value f z) (P.space Y) := h.value_mem F.func mz
  have gm : r (h.value g z) (P.space Y) := h.value_mem G.func mz
  exact (ev T).trans ((eq z mz).trans ((h.restrictBin_value _ fm gm).trans
    ((congrArg₂ (h.bin (P.D.moduleFields 2)) (ev F).symm (ev G).symm).trans ar.symm)))

theorem almostFull : P.functor.AlmostFull N := by
  classical
  intro X Y hx hy
  let Z := Coefficients.integer N
  let U := homs (h:=h) (integerRing N 0) (P.obj X) (P.obj Y)
  let B := FreeModule.coefficients Z (graphHoms h X Y)
  obtain ⟨p,_,ep⟩ := Corner.proj_coded Z hx hy
  let c (f : M) := h.value p (h.value P.inverseAction (P.extend X f))
  have cc : h.ClassMap c := (h.classMap_const p).apply h ((h.classMap_const P.inverseAction).apply h (h.classMap_compose (h.classMap_const _) h.classMap_id))
  obtain ⟨_,e,fe,ev,_⟩ := cc.onSet h U
  have m {f : M} : r f U ↔ P.Linear (X:=X) (Y:=Y) f := mem_homs
  let Φ {f : M} (F : P.Linear (X:=X) (Y:=Y) f) := Corner.proj Z hx hy (P.representative hx hy F)
  have eφ {f : M} (F : P.Linear (X:=X) (Y:=Y) f) : h.value e f=(Φ F).1 := (ev f (m.2 F)).trans (ep (P.representative hx hy F))
  have fn : IsFunction r U B e := h.IsFunction_of_values fe (fun f mf => (eφ (m.1 mf)).symm ▸ (Φ (m.1 mf)).2)
  have incl {f : M} (F : P.Linear (X:=X) (Y:=Y) f) : Corner.incl Z hx hy (Φ F)=P.representative hx hy F :=
    (Corner.incl_proj Z hx hy _).trans (P.representative_corner hx hy F)
  refine ⟨e,⟨fn,?_⟩,⟨fn,?_⟩,?_,?_⟩
  · intro f mf g mg eq
    let F := m.1 mf
    let G := m.1 mg
    have eφ' : Φ F=Φ G := Subtype.ext ((eφ F).symm.trans (eq.trans (eφ G)))
    have same := (incl F).symm.trans ((congrArg (Corner.incl Z hx hy) eφ').trans (incl G))
    apply h.function_ext F.func G.func
    intro x xm
    exact (P.representative_value hx hy F x xm).symm.trans ((congrArg (fun a => h.value (P.act a) x) same).trans (P.representative_value hx hy G x xm))
  · intro z mz
    let v : H (N:=N) X Y := ⟨z,mz⟩
    let J := P.induced_linear hx hy v
    have eq : Φ J=v := by
      change Corner.proj Z hx hy (P.representative hx hy J)=v
      rw [show P.representative hx hy J=Corner.incl Z hx hy v from P.representative_induced hx hy v,Corner.proj_incl]
    exact ⟨_,m.2 J,(eφ J).trans (congrArg Subtype.val eq)⟩
  · intro f mf g mg t mt eq k hk
    let F := m.1 mf
    let G := m.1 mg
    let T := m.1 mt
    let j : FreeModule.Point (r:=r) (graphHoms h X Y) := ⟨k,(mem_graphHoms h).2 hk⟩
    have sum : Φ T=Φ F+Φ G := (congrArg (Corner.proj Z hx hy) (P.representative_add hx hy F G T eq)).trans (map_add _ _ _)
    change h.value (h.value e t) k=h.bin (integerRing N 3) (h.value (h.value e f) k) (h.value (h.value e g) k)
    rw [eφ T,eφ F,eφ G]
    exact congrArg Subtype.val ((congrArg (FreeModule.coeff Z · j) sum).trans (FreeModule.coeff_add Z _ _ j))
  · intro f hf g hg
    let F := P.map_linear hx hy hf
    let i : FreeModule.Point (r:=r) (graphHoms h X Y) := ⟨f,(mem_graphHoms h).2 hf⟩
    let j : FreeModule.Point (r:=r) (graphHoms h X Y) := ⟨g,(mem_graphHoms h).2 hg⟩
    have eb : Φ F=FreeModule.basisVector Z i := by
      change Corner.proj Z hx hy (P.representative hx hy F)=_
      rw [P.representative_map hx hy hf,← Corner.incl_basis Z hx hy i,Corner.proj_incl]
    have δ := (congrArg (FreeModule.coeff Z · j) eb).trans (FreeModule.coeff_basis Z i j)
    change (f=g → h.value (h.value e (P.mapCode (tag h X Y f))) g=integerRing N 2) ∧
      (f≠g → h.value (h.value e (P.mapCode (tag h X Y f))) g=integerRing N 1)
    rw [eφ F]
    constructor
    · intro st
      rw [if_pos (show i=j from Subtype.ext st)] at δ
      exact congrArg Subtype.val δ
    · intro ne
      rw [if_neg (show i≠j from fun eq=>ne (congrArg Subtype.val eq))] at δ
      exact congrArg Subtype.val δ

end
end Cotorsion.GBC.BoundedGraph.GroupRepresentation
