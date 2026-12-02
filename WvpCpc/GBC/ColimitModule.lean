import WvpCpc.GBC.ColimitOperations

namespace Cotorsion.GBC.InternalModule.DirectFamily
open Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {D : DirectFamily h} {R : RingFields M} {t : M} (G : D.Diagram R t)
noncomputable section
include G

theorem jointly_three {u v w : M} (mu : r u (D.colimit t)) (mv : r v (D.colimit t)) (mw : r w (D.colimit t)) :
    ∃ i, r i (D.index t) ∧ ∃ x, r x (D.obj t i 0) ∧ ∃ y, r y (D.obj t i 0) ∧ ∃ z, r z (D.obj t i 0) ∧
      u=D.ι t i x ∧ v=D.ι t i y ∧ w=D.ι t i z := by
  obtain ⟨i,hi,x,mx,y,my,rfl,rfl⟩ := jointly G mu mv
  obtain ⟨j,hj,z,mz,rfl⟩ := D.mem_colimit.1 mw
  obtain ⟨l,hl,il,jl⟩ := G.directed _ hi _ hj
  have A := G.linear _ hi _ hl il
  have B := G.linear _ hj _ hl jl
  exact ⟨l,hl,_,h.value_mem A.func mx,_,h.value_mem A.func my,_,h.value_mem B.func mz,
    (ι_map G hi hl il mx).symm,(ι_map G hi hl il my).symm,(ι_map G hj hl jl mz).symm⟩

theorem module (ring : RingAxioms h R) : RightModule h R (D.fields R t) := by
  obtain ⟨i₀,hi₀⟩ := G.nonempty
  have mz : r (D.zero t) (D.colimit t) := (zero_ι G hi₀).symm ▸ D.ι_mem hi₀ (G.module _ hi₀).zero_mem
  have fa : IsFunction r (D.colimit t) (h.functions (D.colimit t) (D.colimit t)) (D.add t) := by
    apply h.binaryTable_function
    intro u mu v mv
    obtain ⟨i,hi,x,hx,y,hy,rfl,rfl⟩ := jointly G mu mv
    simp only [Function.comp_apply,h.first_pair,h.second_pair,sumValue_ι G hi hx hy]
    exact D.ι_mem hi (h.bin_mem (G.module _ hi).add_func hx hy)
  have fs : IsFunction r (R 0) (h.functions (D.colimit t) (D.colimit t)) (D.smul R t) := by
    apply h.binaryTable_function
    intro a ma v mv
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mv
    simp only [Function.comp_apply,h.first_pair,h.second_pair,scalarValue_ι G hi ma hx]
    exact D.ι_mem hi (h.bin_mem (G.module _ hi).smul_func ma hx)
  refine ⟨⟨mz,fa,?_,?_,?_,?_⟩,fs,?_,?_,?_,?_,?_,?_⟩
  · intro u mu v mv w mw
    obtain ⟨i,hi,x,hx,y,hy,z,hz,rfl,rfl,rfl⟩ := jointly_three G mu mv mw
    let A := G.module _ hi
    change h.bin (D.add t) (h.bin (D.add t) _ _) _=h.bin (D.add t) _ (h.bin (D.add t) _ _)
    rw [add_ι G hi hx hy,add_ι G hi hy hz,add_ι G hi (h.bin_mem A.add_func hx hy) hz,add_ι G hi hx (h.bin_mem A.add_func hy hz),A.assoc _ hx _ hy _ hz]
  · intro u mu
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mu
    change h.bin (D.add t) (D.zero t) _=_
    rw [zero_ι G hi,add_ι G hi (G.module _ hi).zero_mem hx,(G.module _ hi).zero_add _ hx]
  · intro u mu
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mu
    obtain ⟨y,hy,e⟩ := (G.module _ hi).inverse _ hx
    exact ⟨_,D.ι_mem hi hy,(add_ι G hi hy hx).trans ((congrArg (D.ι t i) e).trans (zero_ι G hi).symm)⟩
  · intro u mu v mv
    obtain ⟨i,hi,x,hx,y,hy,rfl,rfl⟩ := jointly G mu mv
    exact (add_ι G hi hx hy).trans ((congrArg (D.ι t i) ((G.module _ hi).comm _ hx _ hy)).trans (add_ι G hi hy hx).symm)
  · intro u mu
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mu
    exact (smul_ι G hi ring.one_mem hx).trans (congrArg (D.ι t i) ((G.module _ hi).one_smul _ hx))
  · intro a ma b mb u mu
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mu
    let A := G.module _ hi
    change h.bin (D.smul R t) _ _=h.bin (D.smul R t) _ (h.bin (D.smul R t) _ _)
    rw [smul_ι G hi (h.bin_mem ring.mul_func mb ma) hx,smul_ι G hi mb hx,smul_ι G hi ma (h.bin_mem A.smul_func mb hx),A.mul_smul _ ma _ mb _ hx]
  · intro a ma u mu v mv
    obtain ⟨i,hi,x,hx,y,hy,rfl,rfl⟩ := jointly G mu mv
    let A := G.module _ hi
    change h.bin (D.smul R t) _ (h.bin (D.add t) _ _)=h.bin (D.add t) (h.bin (D.smul R t) _ _) (h.bin (D.smul R t) _ _)
    rw [add_ι G hi hx hy,smul_ι G hi ma (h.bin_mem A.add_func hx hy),smul_ι G hi ma hx,smul_ι G hi ma hy,
      add_ι G hi (h.bin_mem A.smul_func ma hx) (h.bin_mem A.smul_func ma hy),A.smul_add _ ma _ hx _ hy]
  · intro a ma
    change h.bin (D.smul R t) a (D.zero t)=D.zero t
    rw [zero_ι G hi₀,smul_ι G hi₀ ma (G.module _ hi₀).zero_mem,(G.module _ hi₀).smul_zero _ ma]
  · intro a ma b mb u mu
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mu
    let A := G.module _ hi
    change h.bin (D.smul R t) _ _=h.bin (D.add t) (h.bin (D.smul R t) _ _) (h.bin (D.smul R t) _ _)
    rw [smul_ι G hi (h.bin_mem ring.add_func ma mb) hx,smul_ι G hi ma hx,smul_ι G hi mb hx,
      add_ι G hi (h.bin_mem A.smul_func ma hx) (h.bin_mem A.smul_func mb hx),A.add_smul _ ma _ mb _ hx]
  · intro u mu
    obtain ⟨i,hi,x,hx,rfl⟩ := D.mem_colimit.1 mu
    exact (smul_ι G hi ring.zero_mem hx).trans ((congrArg (D.ι t i) ((G.module _ hi).zero_smul _ hx)).trans (zero_ι G hi).symm)

end
end Cotorsion.GBC.InternalModule.DirectFamily
