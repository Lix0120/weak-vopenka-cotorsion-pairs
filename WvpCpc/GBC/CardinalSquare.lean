import WvpCpc.GBC.TwoPointFibers
import WvpCpc.GBC.WilsonCollapse

namespace Cotorsion.GBC.Wilson.ModelOps
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} (h : Model r classes)
noncomputable section

private theorem small_initial_segments {κ X E : M} (ok : OrdinalIn r κ)
    (initial : ∀ i, r i κ → ∀ f, ¬ Injection h κ i f) (wf : WellFoundedOn h X E)
    (total : ∀ x, r x X → ∀ y, r y X → r (h.opair x y) E ∨ x=y ∨ r (h.opair y x) E)
    (trans : ∀ x, r x X → ∀ y, r y X → ∀ z, r z X → r (h.opair x y) E → r (h.opair y z) E → r (h.opair x z) E)
    (bound : ∀ x, r x X → ∃ B i g, r i κ ∧ Injection h B i g ∧ ∀ y, r y X → r (h.opair y x) E → r y B) :
    ∃ f, Injection h X κ f := by
  obtain ⟨Y,f,ff,mY,collapse⟩ := collapse_exists h X E wf
  have elem (x : M) (hx : r x X) (y : M) (hy : r y X) (xy : r (h.opair x y) E) :
      r (h.value f x) (h.value f y) := (collapse y hy _).2 ⟨x,hx,xy,rfl⟩
  have inj : Injection h X Y f := by
    refine ⟨ff,fun x hx y hy eq => ?_⟩
    rcases total x hx y hy with xy|same|yx
    · exact (h.mem_irrefl _ (eq ▸ elem _ hx _ hy xy)).elim
    · exact same
    · exact (h.mem_irrefl _ (eq.symm ▸ elem _ hy _ hx yx)).elim
  have oY : OrdinalIn r Y := by
    constructor
    · intro t ht z hz
      obtain ⟨x,hx,rfl⟩ := (mY _).1 ht
      obtain ⟨y,hy,_,rfl⟩ := (collapse x hx _).1 hz
      exact h.value_mem ff hy
    · intro t ht z hz b hb
      obtain ⟨x,hx,rfl⟩ := (mY _).1 ht
      obtain ⟨y,hy,yx,rfl⟩ := (collapse x hx _).1 hz
      obtain ⟨s,hs,sy,rfl⟩ := (collapse y hy _).1 hb
      exact elem _ hs _ hx (trans _ hs _ hy _ hx sy yx)
  have sub : SubsetOf r Y κ := by
    apply (h.ordinal_subset oY ok).2
    rcases h.ordinal_trichotomy oY ok with e|e|back
    · exact Or.inl e
    · exact Or.inr e
    obtain ⟨x,hx,top⟩ := (mY κ).1 back
    obtain ⟨B,i,g,hi,bi,bpre⟩ := bound x hx
    have onto : Surjection h X Y f := ⟨ff,fun y hy => by obtain ⟨a,ha,e⟩ := (mY _).1 hy; exact ⟨a,ha,e.symm⟩⟩
    obtain ⟨v,vi,right⟩ := onto.section_injection
    have inY (z : M) (hz : r z κ) := oY.1 κ back z hz
    have res : Injection h κ B (h.restrict v κ) := by
      refine ⟨h.restrict_function (fun z hz => ?_),fun z hz s hs eq =>
        vi.inj z (inY z hz) s (inY s hs) (((h.restrict_value v hz).symm.trans eq).trans (h.restrict_value v hs))⟩
      obtain ⟨a,ha,ax,e⟩ := (collapse x hx _).1 (top ▸ hz)
      have eq := inj.inj _ (h.value_mem vi.func (inY z hz)) _ ha ((right _ (inY z hz)).trans e)
      exact eq.symm ▸ bpre a ha ax
    exact (initial i hi _ (res.then_inj bi)).elim
  exact ⟨f,h.IsFunction_of_values ff (fun x hx => sub _ (h.value_mem ff hx)),inj.inj⟩

/-- A minimal value of a class function on a nonempty set, by foundation. -/
private theorem minimize {v : M → M} (cv : h.ClassMap v) {S : M} (ne : ∃ x, r x S) :
    ∃ t, (∃ x, r x S ∧ v x=t) ∧ ∀ y, r y S → ¬r (v y) t := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨t,ht,least⟩ := h.foundation (h.classImage cv S) ⟨_,(h.mem_classImage cv _ _).2 ⟨a,ha,rfl⟩⟩
  exact ⟨t,(h.mem_classImage cv _ _).1 ht,fun y hy p => least _ p ((h.mem_classImage cv _ _).2 ⟨y,hy,rfl⟩)⟩

private def top (p : M) := h.unionPair (h.first p) (h.second p)
private theorem top_class : h.ClassMap (top h) := h.classMap_unionPair h.classMap_first h.classMap_second

private def Below (p q : M) : Prop := r (top h p) (top h q) ∨ top h p=top h q ∧
    (r (h.first p) (h.first q) ∨ h.first p=h.first q ∧ r (h.second p) (h.second q))

private theorem below_class : {z | Below h (h.first z) (h.second z)} ∈ classes := by
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 0 := .disj (.mem (v 0) (v 1)) (.conj (.eq (v 0) (v 1))
    (.disj (.mem (v 2) (v 3)) (.conj (.eq (v 2) (v 3)) (.mem (v 4) (v 5)))))
  let f := h.first
  let s := h.second
  let a : Fin 6 → M → M := ![top h ∘ f,top h ∘ s,f ∘ f,f ∘ s,s ∘ f,s ∘ s]
  have c (i : Fin 6) : h.ClassMap (a i) := by
    fin_cases i
    · exact h.classMap_first.comp h (top_class h)
    · exact h.classMap_second.comp h (top_class h)
    · exact h.classMap_first.comp h h.classMap_first
    · exact h.classMap_second.comp h h.classMap_first
    · exact h.classMap_first.comp h h.classMap_second
    · exact h.classMap_second.comp h h.classMap_second
  have t := h.formula_class φ (K:=Fin.elim0) (fun i => i.elim0) a c
  simpa [Below,φ,v,a,s,f,SetFormula.interpret,SetTerm.interpret] using t

private theorem min_square {S : M} (ex : ∃ x, r x S) : ∃ p, r p S ∧ ∀ y, r y S → ¬Below h y p := by
  obtain ⟨a,⟨p,hp,ep⟩,least⟩ := minimize h (top_class h) ex
  obtain ⟨S₁,m₁⟩ := h.separation _ ((top_class h).equalizer h (h.classMap_const a)) S
  obtain ⟨b,⟨q,hq,eq⟩,l₁⟩ := minimize h h.classMap_first ⟨p,(m₁ p).2 ⟨hp,ep⟩⟩
  obtain ⟨S₂,m₂⟩ := h.separation _ (h.classMap_first.equalizer h (h.classMap_const b)) S₁
  obtain ⟨_,⟨t,ht,rfl⟩,l₂⟩ := minimize h h.classMap_second ⟨q,(m₂ q).2 ⟨hq,eq⟩⟩
  obtain ⟨t₁,tb⟩ := (m₂ t).1 ht
  obtain ⟨tS,ta⟩ := (m₁ t).1 t₁
  refine ⟨t,tS,fun y hy lt => ?_⟩
  rcases lt with lower|⟨topEq,less|⟨firstEq,less⟩⟩
  · exact least y hy (ta ▸ lower)
  · exact l₁ y ((m₁ y).2 ⟨hy,topEq.trans ta⟩) (tb ▸ less)
  · exact l₂ y ((m₂ y).2 ⟨(m₁ y).2 ⟨hy,topEq.trans ta⟩,firstEq.trans tb⟩) less

private theorem coords {κ p : M} (hp : r p (h.product κ κ)) :
    r (h.first p) κ ∧ r (h.second p) κ ∧ p=h.opair (h.first p) (h.second p) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hp
  simp [hx,hy]

private theorem top_spec {κ p : M} (ok : OrdinalIn r κ) (hp : r p (h.product κ κ)) :
    r (top h p) κ ∧ (r (h.first p) (top h p) ∨ h.first p=top h p) ∧
      (r (h.second p) (top h p) ∨ h.second p=top h p) := by
  obtain ⟨a,b,_⟩ := coords h hp
  have oa := Model.ordinal_mem ok a
  have ob := Model.ordinal_mem ok b
  rcases h.ordinal_trichotomy oa ob with lt|same|gt
  · have e : top h p=h.second p := h.extensional _ _ (fun z => h.mem_unionPair.trans (or_iff_right_of_imp (ob.1 _ lt z)))
    rw [e]; exact ⟨b,Or.inl lt,Or.inr rfl⟩
  · have e : top h p=h.first p := h.extensional _ _ (fun z => h.mem_unionPair.trans (by rw [same]; simp))
    rw [e]; exact ⟨a,Or.inr rfl,Or.inr same.symm⟩
  · have e : top h p=h.first p := h.extensional _ _ (fun z => h.mem_unionPair.trans (or_iff_left_of_imp (oa.1 _ gt z)))
    rw [e]; exact ⟨a,Or.inr rfl,Or.inl gt⟩

private theorem total_square {κ x y : M} (ok : OrdinalIn r κ) (hx : r x (h.product κ κ)) (hy : r y (h.product κ κ)) :
    Below h x y ∨ x=y ∨ Below h y x := by
  let cmp {a b : M} (ha : r a κ) (hb : r b κ) := h.ordinal_trichotomy (Model.ordinal_mem ok ha) (Model.ordinal_mem ok hb)
  rcases cmp (top_spec h ok hx).1 (top_spec h ok hy).1 with lt|et|gt
  · exact Or.inl (Or.inl lt)
  · rcases cmp (coords h hx).1 (coords h hy).1 with lt|ef|gt
    · exact Or.inl (Or.inr ⟨et,Or.inl lt⟩)
    · rcases cmp (coords h hx).2.1 (coords h hy).2.1 with lt|es|gt
      · exact Or.inl (Or.inr ⟨et,Or.inr ⟨ef,lt⟩⟩)
      · exact Or.inr (Or.inl ((coords h hx).2.2.trans ((congrArg₂ h.opair ef es).trans (coords h hy).2.2.symm)))
      · exact Or.inr (Or.inr (Or.inr ⟨et.symm,Or.inr ⟨ef.symm,gt⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨et.symm,Or.inl gt⟩))
  · exact Or.inr (Or.inr (Or.inl gt))

private theorem trans_square {κ x y z : M} (ok : OrdinalIn r κ) (hz : r z (h.product κ κ)) :
    Below h x y → Below h y z → Below h x z := by
  rintro (tx|⟨txy,fxy|⟨efxy,sxy⟩⟩) (ty|⟨tyz,fyz|⟨efyz,syz⟩⟩)
  · exact Or.inl ((Model.ordinal_mem ok (top_spec h ok hz).1).1 _ ty _ tx)
  · exact Or.inl (tyz ▸ tx)
  · exact Or.inl (tyz ▸ tx)
  · exact Or.inl (txy.symm ▸ ty)
  · exact Or.inr ⟨txy.trans tyz,Or.inl ((Model.ordinal_mem ok (coords h hz).1).1 _ fyz _ fxy)⟩
  · exact Or.inr ⟨txy.trans tyz,Or.inl (efyz ▸ fxy)⟩
  · exact Or.inl (txy.symm ▸ ty)
  · exact Or.inr ⟨txy.trans tyz,Or.inl (efxy.symm ▸ fyz)⟩
  · exact Or.inr ⟨txy.trans tyz,Or.inr ⟨efxy.trans efyz,(Model.ordinal_mem ok (coords h hz).2.1).1 _ syz _ sxy⟩⟩

theorem inclusion_injection {A B : M} (sub : SubsetOf r A B) : Injection h A B (h.identity A) :=
  ⟨h.IsFunction_of_values (h.identity_function A) (fun x hx => (h.identity_value hx).symm ▸ sub x hx),fun _ hx _ hy eq =>
    (h.identity_value hx).symm.trans (eq.trans (h.identity_value hy))⟩

private theorem initial_square (N : NaturalNumbers h) {κ : M} (ok : OrdinalIn r κ) (omega : r N.set κ)
    (initial : ∀ i, r i κ → ∀ f, ¬Injection h κ i f)
    (previous : ∀ δ, r δ κ → SubsetOf r N.set δ → ∃ g, Injection h (h.product δ δ) δ g) :
    ∃ f, Injection h (h.product κ κ) κ f := by
  let X := h.product κ κ
  obtain ⟨E,mE⟩ := h.separation _ (below_class h) (h.product X X)
  have edge {p q : M} (hp : r p X) (hq : r q X) : r (h.opair p q) E ↔ Below h p q := by
    have ent := h.pair_mem_product.2 ⟨hp,hq⟩
    simp only [mE,ent,Set.mem_setOf_eq,h.first_pair,h.second_pair,true_and]
  refine small_initial_segments h (E:=E) ok initial (fun S sub ex => ?_) (fun x hx y hy => ?_)
    (fun x hx y hy z hz xy yz => ?_) (fun x hx => ?_)
  · obtain ⟨p,hp,least⟩ := min_square h ex
    exact ⟨p,hp,fun q hq e => least q hq ((edge (sub _ hq) (sub _ hp)).1 e)⟩
  · simpa only [edge hx hy,edge hy hx] using total_square h ok hx hy
  · exact (edge hx hz).2 (trans_square h ok hz ((edge hx hy).1 xy) ((edge hy hz).1 yz))
  · let δ := h.successor (top h x)
    have δκ := N.initial_succ_mem ok (ok.1 _ omega) initial (top_spec h ok hx).1
    have bound (y : M) (hy : r y X) (yx : r (h.opair y x) E) : r y (h.product δ δ) := by
      obtain ⟨_,a,b⟩ := top_spec h ok hy
      have le : r (top h y) (top h x) ∨ top h y=top h x := ((edge hy hx).1 yx).imp_right And.left
      have m (a : M) (ha : r a (top h y) ∨ a=top h y) : r a δ := by
        apply (h.mem_successor _ _).2
        rcases le with lt|eq
        · exact Or.inr (ha.elim ((Model.ordinal_mem ok (top_spec h ok hx).1).1 _ lt a) (fun e => e.symm ▸ lt))
        · exact eq ▸ ha.symm
      exact (coords h hy).2.2 ▸ h.pair_mem_product.2 ⟨m _ a,m _ b⟩
    rcases h.ordinal_trichotomy N.ordinal (Model.ordinal_mem ok δκ) with lt|eq|gt
    · obtain ⟨g,gi⟩ := previous δ δκ ((Model.ordinal_mem ok δκ).1 _ lt)
      exact ⟨_,δ,g,δκ,gi,bound⟩
    · obtain ⟨g,gi⟩ := previous δ δκ (fun z hi => show r z (h.successor (top h x)) from eq ▸ hi)
      exact ⟨_,δ,g,δκ,gi,bound⟩
    · have j := inclusion_injection h (N.ordinal.1 _ gt)
      obtain ⟨_,F⟩ := j.prod_map j
      obtain ⟨_,G⟩ := N.product_injection
      exact ⟨_,N.set,_,omega,F.then_inj G,bound⟩

/-- For every infinite ordinal α, there is an injection α × α → α in the model. -/
theorem square_injection (N : NaturalNumbers h) {α : M} (oa : OrdinalIn r α) (inf : SubsetOf r N.set α) :
    ∃ f, Injection h (h.product α α) α f := by
  classical
  by_contra no
  let I := {p | Injection h (h.product (h.first p) (h.first p)) (h.first p) (h.second p)}
  have cI : I ∈ classes := injection_class h (h.classMap_product h.classMap_first h.classMap_first) h.classMap_first h.classMap_second
  let v := Expr.var (A:=ℕ)
  let φ : SetFormula 2 := .conj (.pred 0 (v 0)) (.conj (.allIn 2 (v 1) (.mem (v 2) (v 0)))
    ((SetFormula.ex 2 (.pred 1 (.pair (v 0) (v 2)))).imp .falsum))
  let C := {δ | OrdinalIn r δ ∧ SubsetOf r N.set δ ∧ ¬∃g, Injection h (h.product δ δ) δ g}
  have cC : C ∈ classes := by
    let K : Fin 2 → Set M := ![{δ | OrdinalIn r δ}, I]
    have cl := h.formula_class φ (K:=K) (fun j => by fin_cases j <;> first | exact h.ordinalClass_mem | exact cI)
      ![id,fun _ => N.set] (fun i => by fin_cases i <;> first | exact h.classMap_id | exact h.classMap_const _)
    simpa [C,φ,v,SetFormula.allIn,SetFormula.interpret,SetTerm.interpret,I,K,Function.update,SubsetOf] using cl
  obtain ⟨κ,hκ,min⟩ := h.class_foundation cC ⟨α,oa,inf,no⟩
  obtain ⟨ok,ωκ,bad⟩ := hκ
  have previous (δ : M) (dk : r δ κ) (wd : SubsetOf r N.set δ) : ∃ f, Injection h (h.product δ δ) δ f := by
    by_contra n
    exact min δ dk ⟨Model.ordinal_mem ok dk,wd,n⟩
  rcases (h.ordinal_subset N.ordinal ok).1 ωκ with omega|eq
  · by_cases initial : ∀ i, r i κ → ∀ f, ¬Injection h κ i f
    · exact bad (initial_square h N ok omega initial previous)
    · push_neg at initial
      obtain ⟨δ,dk,g,gi⟩ := initial
      have wd : SubsetOf r N.set δ := by
        rcases h.ordinal_trichotomy N.ordinal (Model.ordinal_mem ok dk) with lt|same|gt
        · exact (Model.ordinal_mem ok dk).1 _ lt
        · exact fun _ hw => same ▸ hw
        · exact (N.not_injection_of_lt gt ok dk g gi).elim
      obtain ⟨_,p⟩ := gi.prod_map gi
      obtain ⟨_,j⟩ := previous δ dk wd
      exact bad ⟨_,(p.then_inj j).then_inj (inclusion_injection h (ok.1 _ dk))⟩
  · exact bad (eq ▸ N.product_injection)

end
end Cotorsion.GBC.Wilson.ModelOps
