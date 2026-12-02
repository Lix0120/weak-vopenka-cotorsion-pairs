import WvpCpc.Generic.CoherentLifts
import WvpCpc.Generic.Rules

namespace Cotorsion.PointedBasis.Translations
open Function Set Generic Cardinal
universe u
noncomputable section
variable {D : Type u} [SemilatticeSup D] {P : PointedBasis.{u,u} D} (T : P.Translations)

private inductive Atom where
  | index : D → Atom
  | basis : (Σ i, P.B i) → Atom
  | vector : (Σ i, P.Vec i) → Atom
  | attack : InverseSets.Attack.Node (U := T.system) → Atom

private def add? (v w : Σ i, P.Vec i) : Option (Atom T) := by
  classical
  exact if h : w.1 = v.1 then some (.vector ⟨v.1,v.2 + (h ▸ w.2)⟩) else none

private def res? (i : D) (v : Σ i, P.Vec i) : Option (Atom T) := by
  classical
  exact if h : i ≤ v.1 then some (.vector ⟨i,T.system.res h v.2⟩) else none

private def first? (i : D) (root : ∀ x : P.Vec i, T.system.Attack i x) (v : Σ j, P.Vec j) : Option (Atom T) := by
  classical
  exact if h : v.1 = i then some (.attack ⟨i,h ▸ v.2,root _⟩) else none

private def child? (n : InverseSets.Attack.Node (U := T.system)) (v : Σ j, P.Vec j) : Option (Atom T) := by
  classical
  let t := n.2.2
  exact if h : v.1 = t.stage then
    let y : P.Vec t.stage := h ▸ v.2
    if e : T.system.res t.le_stage y = n.2.1 then some (.attack ⟨t.stage,y,t.child y e⟩) else none
  else none

/-- Player II has a winning reply at every first move in the game of Theorem 3.1. -/
theorem exists_winning (upper : ∀ s : Set D, #s ≤ ℵ₁ → ∃ d, ∀ j ∈ s, j ≤ d)
    (i₀ : D) : ∃ x : P.Vec i₀, T.system.Winning i₀ x := by
  classical
  by_contra! hn
  let root (x : P.Vec i₀) := (not_isEmpty_iff.mp (hn x)).some
  let Ω := Atom T
  let idx : D ↪ Ω := ⟨Atom.index,fun _ _ => Atom.index.inj⟩
  let vec : (Σ i, P.Vec i) ↪ Ω := ⟨Atom.vector,fun _ _ => Atom.vector.inj⟩
  let bas : (Σ i, P.B i) ↪ Ω := ⟨Atom.basis,fun _ _ => Atom.basis.inj⟩
  let atk : InverseSets.Attack.Node (U := T.system) ↪ Ω := ⟨Atom.attack,fun _ _ => Atom.attack.inj⟩
  let rSup := Operation.pair idx idx (fun i j => idx (i ⊔ j))
  let rZero := Operation.unary idx (fun i => vec ⟨i,0⟩)
  let rOne := Operation.unary bas (fun b => vec ⟨b.1,Finsupp.single b.2 1⟩)
  let rAdd := Operation.partialPair vec vec (T.add?)
  let rRes := Operation.partialPair idx vec (T.res?)
  let support (v : Σ i, P.Vec i) := (fun b => bas ⟨v.1,b⟩) '' (↑v.2.support : Set (P.B v.1))
  let rSupport := Operation.binary vec vec (fun v _ => support v) (fun v _ => (v.2.support.finite_toSet.image _).countable)
  let rFirst := Operation.partialPair vec vec (fun v _ => T.first? i₀ root v)
  let rStage := Operation.unary atk (fun t => idx t.2.2.stage)
  let rChild := Operation.partialPair atk vec (T.child?)
  let ops : Finset (Operation Ω) := {rSup,rZero,rOne,rAdd,rRes,rSupport,rFirst,rStage,rChild}
  obtain ⟨N,hs,cl,⟨A,hA⟩,hseq⟩ := exists_closed idx i₀ upper ops
  let stages := idx ⁻¹' N
  let K (i : stages) := {b : P.B i.val | bas ⟨i.val,b⟩ ∈ N}
  have zero (i : stages) : vec ⟨i.val,0⟩ ∈ N :=
    Operation.mem_unary N _ _ (cl rZero (by simp [ops])) _ i.prop
  have add (i : D) (x y : P.Vec i) (hx : vec ⟨i,x⟩ ∈ N) (hy : vec ⟨i,y⟩ ∈ N) : vec ⟨i,x+y⟩ ∈ N :=
    Operation.mem_partialPair N _ _ _ (cl rAdd (by simp [ops])) _ hx _ hy (by simp [add?,vec])
  have represented (i : stages) (x : P.Vec i.val) (hx : ∀ b ∈ x.support,b ∈ K i) : vec ⟨i.val,x⟩ ∈ N := by
    let M : AddSubmonoid (P.Vec i.val) := {
      carrier := {v | vec ⟨i.val,v⟩ ∈ N}
      zero_mem' := zero i
      add_mem' := fun h g => add _ _ _ h g }
    change x ∈ M
    rw [← Finsupp.sum_single x]
    apply M.sum_mem
    intro b hb
    have he : x b = 1 := by
      have hh := Finsupp.mem_support_iff.mp hb
      have opts : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      exact (opts _).resolve_left hh
    rw [he]
    exact Operation.mem_unary N _ _ (cl rOne (by simp [ops])) _ (hx b hb)
  have closed (i j : stages) (h : i.val ≤ j.val) (v : P.Vec j.val) (hv : ∀ b ∈ v.support,b ∈ K j) :
      ∀ b ∈ (T.system.res h v : P.Vec i.val).support,b ∈ K i := by
    have hr := Operation.mem_partialPair N _ _ _ (cl rRes (by simp [ops])) _ i.prop _ (represented j v hv)
      (show T.res? i.val ⟨j.val,v⟩ = some (vec ⟨i.val,T.system.res h v⟩) by simp [res?,h,vec])
    intro b hb
    apply cl rSupport (by simp [ops]) _ hr _ hr
    dsimp only [rSupport]
    rw [Operation.binary_apply]
    exact ⟨b,hb,rfl⟩
  have supClosed (i : D) (hi : i ∈ stages) (j : D) (hj : j ∈ stages) : i ⊔ j ∈ stages :=
    Operation.mem_pair N _ _ _ (cl rSup (by simp [ops])) _ hi _ hj
  have seq (f : ℕ → stages) : ∃ d : stages, ∀ n, f n ≤ d := by
    obtain ⟨d,hd,hn⟩ := hseq (fun n => (f n).val) (fun n => (f n).prop)
    exact ⟨⟨d,hd⟩,hn⟩
  obtain ⟨s,mem,coh⟩ := T.coherent_lifts stages ⟨i₀,hs⟩ supClosed seq A (fun i => hA _ i.prop) K closed
  have sv (i : stages) : vec ⟨i.val,s i⟩ ∈ N := represented i _ (mem i)
  have dead (n : InverseSets.Attack.Node (U := T.system)) :
      atk n ∈ N → ∀ hi : n.1 ∈ stages, n.2.1 = s ⟨n.1,hi⟩ → False := by
    induction n using InverseSets.Attack.wf.induction with
    | h n ih =>
      intro hn hstage eqn
      let t := n.2.2
      have hj : t.stage ∈ stages := Operation.mem_unary N _ _ (cl rStage (by simp [ops])) _ hn
      let j : stages := ⟨t.stage,hj⟩
      have e : T.system.res t.le_stage (s j) = n.2.1 := (coh ⟨_,hstage⟩ j t.le_stage).trans eqn.symm
      let c : InverseSets.Attack.Node (U := T.system) := ⟨t.stage,s j,t.child (s j) e⟩
      have hc : atk c ∈ N := Operation.mem_partialPair N _ _ _ (cl rChild (by simp [ops])) _ hn _ (sv j)
        (by simp [child?,t,j,c,atk,e])
      exact ih c (.mk t (s j) e) hc hj rfl
  let i : stages := ⟨i₀,hs⟩
  let n : InverseSets.Attack.Node (U := T.system) := ⟨i₀,s i,root (s i)⟩
  have hroot : atk n ∈ N := Operation.mem_partialPair N _ _ _ (cl rFirst (by simp [ops])) _ (sv i) _ (sv i)
    (by simp [first?,i,n,atk])
  exact dead n hroot hs rfl

end
end Cotorsion.PointedBasis.Translations
