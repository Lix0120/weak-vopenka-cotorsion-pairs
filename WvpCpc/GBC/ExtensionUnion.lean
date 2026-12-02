import WvpCpc.GBC.UnionModules

namespace Cotorsion.GBC.InternalModule
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {R : RingFields M} {X : Fields M} {U C : M}

private theorem choose_pair_stage (C : M) (Y : M → Fields M) (carrier : h.ClassMap (fun z => Y z 0)) :
    ∃ f : M → M, h.ClassMap f ∧ ∀ x y, (∃ i, r i C ∧ r x (Y i 0) ∧ r y (Y i 0)) →
      r (f (h.opair x y)) C ∧ r x (Y (f (h.opair x y)) 0) ∧ r y (Y (f (h.opair x y)) 0) := by
  let F := {z | r (h.second z) C ∧ r (h.first (h.first z)) (Y (h.second z) 0) ∧ r (h.second (h.first z)) (Y (h.second z) 0)}
  have cv := h.classMap_second.comp h carrier
  have hf : F ∈ classes := h.and_class (h.classMap_second.membership h (h.classMap_const C))
    (h.and_class ((h.classMap_first.comp h h.classMap_first).membership h cv) ((h.classMap_first.comp h h.classMap_second).membership h cv))
  have rel (x y i : M) : Rel r F (h.opair x y) i ↔ r i C ∧ r x (Y i 0) ∧ r y (Y i 0) := by simp [h.rel_iff,F]
  obtain ⟨f,fc,e⟩ := h.choiceMap hf
  exact ⟨f,fc,fun x y ex => (rel _ _ _).1 (e _ (by obtain ⟨i,hi⟩ := ex; exact ⟨i,(rel _ _ _).2 hi⟩))⟩

/-- A nonempty chain of bounded essential extensions has its union in the same set of extensions. -/
theorem boundedExtension_union (ring : RingAxioms h R) (n : ∃ i, r i C)
    (mods : ∀ i, r i C → BoundedExtension h R X U (readFields h i))
    (cmp : ∀ i, r i C → ∀ j, r j C →
      IsSubmodule h R (readFields h i) (readFields h j) ∨ IsSubmodule h R (readFields h j) (readFields h i)) :
    ∃ T, BoundedExtension h R X U T ∧ ∀ i, r i C → IsSubmodule h R (readFields h i) T := by
  let Y := readFields h
  have cls := readFields_class h
  obtain ⟨B,_,_,_,b⟩ := (cls 0).onSet h C
  let V := h.unionSet B
  have mem (x : M) : r x V ↔ ∃ i, r i C ∧ r x (Y i 0) := by
    rw [show V = _ from rfl,h.mem_unionSet]
    constructor
    · rintro ⟨u,hu,hx⟩
      obtain ⟨i,hi,rfl⟩ := (b u).1 hu
      exact ⟨i,hi,hx⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨_,(b _).2 ⟨i,hi,rfl⟩,hx⟩
  have pair {x y : M} (hx : r x V) (hy : r y V) : ∃ i, r i C ∧ r x (Y i 0) ∧ r y (Y i 0) := by
    obtain ⟨i,hi,xi⟩ := (mem x).1 hx
    obtain ⟨j,hj,yj⟩ := (mem y).1 hy
    rcases cmp _ hi _ hj with ij | ji
    · exact ⟨j,hj,ij.subset _ xi,yj⟩
    · exact ⟨i,hi,xi,ji.subset _ yj⟩
  have three {x y z : M} (hx : r x V) (hy : r y V) (hz : r z V) :
      ∃ i, r i C ∧ r x (Y i 0) ∧ r y (Y i 0) ∧ r z (Y i 0) := by
    obtain ⟨i,hi,xi,yi⟩ := pair hx hy
    obtain ⟨j,hj,zj⟩ := (mem _).1 hz
    rcases cmp _ hi _ hj with ij | ji
    · exact ⟨j,hj,ij.subset _ xi,ij.subset _ yi,zj⟩
    · exact ⟨i,hi,xi,yi,ji.subset _ zj⟩
  obtain ⟨f,fc,pick⟩ := choose_pair_stage C Y (cls 0)
  let d (x : M) := f (h.opair x x)
  have dc : h.ClassMap d := (h.classMap_id.pair h h.classMap_id).comp h fc
  have single {x : M} (hx : r x V) := pick x x (pair hx hx)
  have af := (((fc.comp h (cls 2)).apply h h.classMap_first).apply h h.classMap_second)
  obtain ⟨add,addF,addV⟩ := af.curry (X := V) (Y := V) (Z := V) (fun x hx y hy => by
    obtain ⟨ci,xi,yi⟩ := pick _ _ (pair hx hy)
    simpa [Function.comp_def,Y] using (mem _).2 ⟨_,ci,h.bin_mem (mods _ ci).module.add_func xi yi⟩)
  have sg := (((h.classMap_second.comp h (dc.comp h (cls 3))).apply h h.classMap_first).apply h h.classMap_second)
  obtain ⟨smul,smulF,smulV⟩ := sg.curry (X := R 0) (Y := V) (Z := V) (fun a ha x hx => by
    obtain ⟨ci,xi,_⟩ := single hx
    simpa [Function.comp_def,Y,d] using (mem _).2 ⟨_,ci,h.bin_mem (mods _ ci).module.smul_func ha xi⟩)
  let T : Fields M := ![V,X 1,add,smul]
  have stage (i : M) (hi : r i C) : IsSubmodule h R (Y i) T := by
    have inc (x : M) (hx : r x (Y i 0)) : r x V := (mem _).2 ⟨i,hi,hx⟩
    refine ⟨inc,(mods _ hi).inclusion.zero.symm,?_,?_⟩
    · intro x hx y hy
      let j := f (h.opair x y)
      obtain ⟨cj,xj,yj⟩ := pick x y ⟨i,hi,hx,hy⟩
      have e : h.bin add x y = h.bin (Y j 2) x y := by simpa [Function.comp_def,j,Y] using addV x (inc x hx) y (inc y hy)
      change _ = h.bin add x y
      rw [e]
      rcases cmp i hi j cj with ij | ji
      · exact ij.add _ hx _ hy
      · exact (ji.add _ xj _ yj).symm
    · intro a ha x hx
      obtain ⟨cj,xj,_⟩ := single (inc x hx)
      have e : h.bin smul a x = h.bin (Y (d x) 3) a x := by simpa [Function.comp_def,Y] using smulV a ha x (inc x hx)
      change _ = h.bin smul a x
      rw [e]
      rcases cmp i hi (d x) cj with ij | ji
      · exact ij.smul _ ha _ hx
      · exact (ji.smul _ ha _ xj).symm
  obtain ⟨b,hb⟩ := n
  have modT : RightModule h R T := RightModule.of_union ring (fun i hi => (mods i hi).module) stage
    (fun x hx => (mem _).1 hx) (fun _ hx _ hy _ hz => three hx hy hz) ⟨b,hb⟩ addF smulF
  refine ⟨T,⟨modT,?_,(mods _ hb).inclusion.trans (stage _ hb),?_⟩,stage⟩
  · intro x hx
    obtain ⟨i,hi,xi⟩ := (mem _).1 hx
    exact (mods _ hi).bounded _ xi
  · intro x hx nz
    obtain ⟨i,hi,xi⟩ := (mem _).1 hx
    have p := stage _ hi
    obtain ⟨a,ha,z,hz,e,ne⟩ := (mods _ hi).essential _ xi (fun eqn => nz (eqn.trans p.zero))
    exact ⟨a,ha,z,hz,(p.smul _ ha _ xi).symm.trans e,fun eqn => ne (eqn.trans p.zero.symm)⟩

end Cotorsion.GBC.InternalModule
