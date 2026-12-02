import WvpCpc.Generic.Winning

namespace Cotorsion
open Set Cardinal
universe u
noncomputable section

namespace PointedBasis
variable {D : Type u} [SemilatticeSup D] (P : PointedBasis.{u,u} D)

/-- Compatible basis elements over the finite conditions of the collapse. -/
structure CollapseThread {V : Type u} (request : V → D) where
  stage : List V → D
  grows : ∀ v l, stage l ≤ stage (v :: l)
  covers : ∀ v l, request v ≤ stage (v :: l)
  label : ∀ l, P.B (stage l)
  coherent : ∀ v l, P.point (grows v l) (label (v :: l)) = some (label l)

namespace Translations
variable {P} (T : P.Translations)

private structure State where
  stage : D
  left : P.Vec stage
  right : P.Vec stage
  winL : T.system.Winning stage left
  winR : T.system.Winning stage right
  label : P.B stage
  member : label ∈ (left-right).support

private theorem next (s : State T) (e : D) :
    ∃ t : State T, ∃ h : s.stage ≤ t.stage, e ≤ t.stage ∧ P.point h t.label = some s.label := by
  let d := s.stage ⊔ e
  have h : s.stage ≤ d := le_sup_left
  obtain ⟨x,hx,wx⟩ := (T.system.winning_iff _ _).mp s.winL d h
  obtain ⟨y,hy,wy⟩ := (T.system.winning_iff _ _).mp s.winR d h
  let x' : P.Vec d := x
  let y' : P.Vec d := y
  let delta := x' - y'
  have eqn : P.push h delta = s.left - s.right := by
    change P.push h (_ - _) = _
    rw [map_sub]
    change P.push h x' + T.shift h = s.left at hx
    change P.push h y' + T.shift h = s.right at hy
    rw [← hx,← hy,add_sub_add_right_eq_sub]
  obtain ⟨b,hb,he⟩ := P.exists_point_of_mem_support h delta _ (eqn.symm ▸ s.member)
  exact ⟨⟨d,x',y',wx,wy,b,hb⟩,h,le_sup_right,he⟩

/-- The two plays against player II yield a name for a coherent family of nonbase
elements in the collapse of the ground vertex set. -/
theorem section_or_collapse (upper : ∀ s : Set D, #s ≤ ℵ₁ → ∃ d, ∀ j ∈ s, j ≤ d)
    {V : Type u} (request : V → D) : Nonempty T.system.Sections ∨ Nonempty (P.CollapseThread request) := by
  classical
  by_cases hs : Nonempty T.system.Sections
  · exact Or.inl hs
  right
  choose x wx using T.exists_winning upper
  have fail : ¬ ∀ (i j : D) (h : i ≤ j), P.push h (x j) + T.shift h = x i := fun h => hs ⟨⟨x,h⟩⟩
  push_neg at fail
  obtain ⟨i,j,h,hn⟩ := fail
  obtain ⟨y,hy,wy⟩ := (T.system.winning_iff _ _).mp (wx i) j h
  have ne : x j ≠ (y : P.Vec j) := fun he => hn (he ▸ hy)
  obtain ⟨b,hb⟩ := Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr ne)
  let first : State T := ⟨j,x j,y,wx j,wy,b,hb⟩
  let grow (s : State T) (v : V) := (T.next s (request v)).choose
  let path : List V → State T := List.foldr (fun v s => grow s v) first
  have moves (v : V) (l : List V) : ∃ h : (path l).stage ≤ (path (v :: l)).stage,
      request v ≤ (path (v :: l)).stage ∧ P.point h (path (v :: l)).label = some (path l).label :=
    (T.next (path l) (request v)).choose_spec
  exact ⟨⟨fun l => (path l).stage,fun v l => (moves v l).choose,fun v l => (moves v l).choose_spec.1,
    fun l => (path l).label,fun v l => (moves v l).choose_spec.2⟩⟩

end Translations
end PointedBasis
end
end Cotorsion
