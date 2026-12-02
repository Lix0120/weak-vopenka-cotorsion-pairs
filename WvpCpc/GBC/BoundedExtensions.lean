import WvpCpc.GBC.ExtensionCarrier

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X E T Y : Fields M} {U : M}

structure IsSubmodule (h : Model r classes) (R : RingFields M) (X E : Fields M) : Prop where
  subset : SubsetOf r (X 0) (E 0)
  zero : X 1 = E 1
  add : ∀ x, r x (X 0) → ∀ y, r y (X 0) → h.bin (X 2) x y = h.bin (E 2) x y
  smul : ∀ a, r a (R 0) → ∀ x, r x (X 0) → h.bin (X 3) a x = h.bin (E 3) a x

namespace IsSubmodule
theorem refl (X : Fields M) : IsSubmodule h R X X := ⟨fun _ hx => hx,rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem trans (p : IsSubmodule h R X E) (q : IsSubmodule h R E T) : IsSubmodule h R X T :=
  ⟨fun _ hx => q.subset _ (p.subset _ hx),p.zero.trans q.zero,
    fun x hx y hy => (p.add x hx y hy).trans (q.add _ (p.subset _ hx) _ (p.subset _ hy)),
    fun a ha x hx => (p.smul a ha x hx).trans (q.smul _ ha _ (p.subset _ hx))⟩

theorem linear (p : IsSubmodule h R X E) (hX : RightModule h R X) : Linear h (R 0) X E (h.identity (X 0)) := by
  refine ⟨h.IsFunction_of_values (h.identity_function _) (fun x hx => (h.identity_value hx).symm ▸ p.subset x hx),?_,?_⟩
  · intro a ha b hb
    rw [h.identity_value (h.bin_mem hX.add_func ha hb),h.identity_value ha,h.identity_value hb,p.add _ ha _ hb]
  · intro a ha x hx
    rw [h.identity_value (h.bin_mem hX.smul_func ha hx),h.identity_value hx,p.smul _ ha _ hx]

theorem eq_of_carrier (p : IsSubmodule h R X E) (hX : RightModule h R X) (hE : RightModule h R E)
    (eqn : X 0 = E 0) : X = E := by
  have add' := hE.add_func
  have smul' := hE.smul_func
  rw [← eqn] at add' smul'
  have a := h.function_ext hX.add_func add' (fun x hx => h.function_ext
    (h.mem_functions.1 (h.value_mem hX.add_func hx)) (h.mem_functions.1 (h.value_mem add' hx)) (fun y hy => p.add _ hx _ hy))
  have s := h.function_ext hX.smul_func smul' (fun t ht => h.function_ext
    (h.mem_functions.1 (h.value_mem hX.smul_func ht)) (h.mem_functions.1 (h.value_mem smul' ht)) (fun x hx => p.smul _ ht _ hx))
  funext i
  fin_cases i <;> first | exact eqn | exact p.zero | exact a | exact s
end IsSubmodule

private theorem transport_module (ring : RingAxioms h R) (hY : RightModule h R Y) {B g : M}
    (fg : IsFunction r (Y 0) B g) (onto : ∀ b, r b B → ∃ y, r y (Y 0) ∧ h.value g y = b)
    (inj : ∀ x, r x (Y 0) → ∀ y, r y (Y 0) → h.value g x = h.value g y → x = y) :
    ∃ T : Fields M, T 0 = B ∧ RightModule h R T ∧ Linear h (R 0) Y T g := by
  obtain ⟨add,fa,ea⟩ := h.binary_desc fg onto fg onto fg hY.add_func (fun a ha b hb c hc d hd ac bd => by
    rw [inj _ ha _ hc ac,inj _ hb _ hd bd])
  have ids (a : M) (ha : r a (R 0)) : ∃ b, r b (R 0) ∧ h.value (h.identity (R 0)) b = a := ⟨a,ha,h.identity_value ha⟩
  obtain ⟨smul,fs,es⟩ := h.binary_desc (h.identity_function (R 0)) ids fg onto fg hY.smul_func (fun a ha b hb c hc d hd ac bd => by
    rw [h.identity_value ha,h.identity_value hc] at ac
    rw [ac,inj _ hb _ hd bd])
  let T : Fields M := ![B,h.value g (Y 1),add,smul]
  have L : Linear h (R 0) Y T g := ⟨fg,fun a ha b hb => (ea _ ha _ hb).symm,
    fun a ha b hb => by simpa only [T,h.identity_value ha] using (es _ ha _ hb).symm⟩
  exact ⟨T,rfl,RightModule.of_projection ring hY L onto rfl fa fs,L⟩

structure BoundedExtension (h : Model r classes) (R : RingFields M) (X : Fields M) (U : M) (E : Fields M) : Prop where
  module : RightModule h R E
  bounded : SubsetOf r (E 0) U
  inclusion : IsSubmodule h R X E
  essential : Essential h R X E (h.identity (X 0))

/-- A proper essential extension of E over X gives a larger bounded essential extension containing E as a submodule. -/
theorem BoundedExtension.larger (ring : RingAxioms h R) (hX : RightModule h R X)
    (e : BoundedExtension h R X (h.extensionCarrier (X 0) (h.functions (R 0) (X 0))) E)
    {i : M} (hY : RightModule h R Y) (I : Linear h (R 0) E Y i)
    (mono : ∀ x, r x (E 0) → ∀ y, r y (E 0) → h.value i x = h.value i y → x = y)
    (essential : Essential h R E Y i) (proper : ∃ y, r y (Y 0) ∧ ∀ x, r x (E 0) → h.value i x ≠ y) :
    ∃ T, BoundedExtension h R X (h.extensionCarrier (X 0) (h.functions (R 0) (X 0))) T ∧ IsSubmodule h R E T ∧ E 0 ≠ T 0 := by
  let j := h.identity (X 0)
  have J := e.inclusion.linear hX
  have L := J.compose h hX I
  have old (x : M) (hx : r x (X 0)) : h.value (h.compose j i) x = h.value i x := by rw [h.compose_value J.func hx,h.identity_value hx]
  have inj (x : M) (hx : r x (X 0)) (y : M) (hy : r y (X 0)) (eqn : h.value (h.compose j i) x = h.value (h.compose j i) y) : x = y :=
    mono _ (e.inclusion.subset _ hx) _ (e.inclusion.subset _ hy) ((old _ hx).symm.trans (eqn.trans (old _ hy)))
  have ess := e.essential.comp ring e.module hY J I mono essential
  obtain ⟨t,ft,it⟩ := ess.bound ring hX hY L inj
  obtain ⟨B,g,bnd,fg,sur,ig,fix⟩ := h.extend_embedding e.bounded I.func ft mono it
  obtain ⟨T,eqn,hT,G⟩ := transport_module ring hY fg sur ig
  rw [← eqn] at bnd fg sur
  have sub : IsSubmodule h R E T := by
    refine ⟨fun x hx => fix _ hx ▸ h.value_mem fg (h.value_mem I.func hx),?_,?_,?_⟩
    · have v := fix _ e.module.zero_mem
      rw [I.map_zero h e.module hY,G.map_zero h hY hT] at v
      exact v.symm
    · intro x hx y hy
      have a := fix _ (h.bin_mem e.module.add_func hx hy)
      rw [I.map_add _ hx _ hy,G.map_add _ (h.value_mem I.func hx) _ (h.value_mem I.func hy),fix _ hx,fix _ hy] at a
      exact a.symm
    · intro a ha x hx
      have s := fix _ (h.bin_mem e.module.smul_func ha hx)
      rw [I.map_smul _ ha _ hx,G.map_smul _ ha _ (h.value_mem I.func hx),fix _ hx] at s
      exact s.symm
  refine ⟨T,⟨hT,bnd,e.inclusion.trans sub,?_⟩,sub,?_⟩
  · intro z hz nz
    obtain ⟨y,hy,rfl⟩ := sur _ hz
    have ny : y ≠ Y 1 := fun hy' => nz (hy' ▸ G.map_zero h hY hT)
    obtain ⟨a,ha,x,hx,ax,nx⟩ := ess y hy ny
    rw [old _ hx] at ax nx
    have xf := fix x (e.inclusion.subset _ hx)
    refine ⟨a,ha,x,hx,?_,?_⟩
    · rw [← G.map_smul _ ha _ hy,ax,xf,h.identity_value hx]
    · rw [h.identity_value hx]
      intro xz
      apply nx
      rw [← sub.zero] at xz
      rw [xz,I.map_zero h e.module hY]
  · intro he
    obtain ⟨y,hy,ny⟩ := proper
    have oldmem : r (h.value g y) (E 0) := he ▸ h.value_mem fg hy
    exact ny _ oldmem (ig _ (h.value_mem I.func oldmem) _ hy (fix _ oldmem))

end Cotorsion.GBC.InternalModule
