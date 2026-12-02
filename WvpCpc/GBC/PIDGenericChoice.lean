import WvpCpc.GBC.PIDGroundOrder
import WvpCpc.GBC.PIDGenericClasses

namespace Cotorsion.GBC.ForcingOrder
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {P : ForcingOrder h} {G : Set M} (g : P.Generic G)
noncomputable section

def orderedName (P : ForcingOrder h) (x y : M) := P.pairName (P.pairName x x) (P.pairName x y)

theorem orderedName_class {x y : M → M} (cx : h.ClassMap x) (cy : h.ClassMap y) : h.ClassMap (fun v => P.orderedName (x v) (y v)) :=
  P.pairName_class (P.pairName_class cx cx) (P.pairName_class cx cy)

theorem Generic.val_ordered (x y : M) : OrderedPair g.member (g.val x) (g.val y) (g.val (P.orderedName x y)) :=
  ⟨_,_,g.val_pairName x x,g.val_pairName x y,g.val_pairName _ _⟩

private theorem coordinates {A : Type*} {m : A → A → Prop} {x y a b t : A} (left : OrderedPair m x y t)
    (right : OrderedPair m a b t) : x=a ∧ y=b := by
  obtain ⟨s,u,ss,su,st⟩ := left
  obtain ⟨v,w,vv,vw,vt⟩ := right
  have first (k : A) (kt : m k t) : m x k := ((st k).1 kt).elim (fun e => e ▸ (ss x).2 (Or.inl rfl)) (fun e => e ▸ (su x).2 (Or.inl rfl))
  have xa : x=a := or_self_iff.1 ((vv _).1 (first v ((vt _).2 (Or.inl rfl))))
  subst a
  have cross {a b c k z : A} (aa : PairSet m x x a) (bb : PairSet m x b c) (tt : PairSet m a c t) (kt : m k t) (zk : m z k) : z=x ∨ z=b :=
    ((tt k).1 kt).elim (fun e => Or.inl (or_self_iff.1 ((aa z).1 (e ▸ zk)))) (fun e => (bb z).1 (e ▸ zk))
  have yb := cross vv vw vt ((st _).2 (Or.inr rfl)) ((su _).2 (Or.inr rfl))
  have by' := cross ss su st ((vt _).2 (Or.inr rfl)) ((vw _).2 (Or.inr rfl))
  exact ⟨rfl,yb.elim (fun yx => by'.elim (fun bx => yx.trans bx.symm) Eq.symm) id⟩

/-- A persistent predicate respecting equality gives a class name by taking dense closure. -/
def regularName (P : ForcingOrder h) (A : M → M → Prop)
    (cls : ∀ {x p : M → M}, h.ClassMap x → h.ClassMap p → {i | A (x i) (p i)} ∈ classes)
    (mono : ∀ {x p q}, r p P.carrier → r q P.carrier → P.Le q p → A x p → A x q)
    (congr : ∀ {x y p}, r p P.carrier → P.ForcesEq x y p → A x p → A y p) : P.ClassName where
  holds x p := ∀ q, r q P.carrier → P.Le q p → ∃ t, r t P.carrier ∧ P.Le t q ∧ A x t
  definable := by
    intro x p cx cp
    apply h.all_mem_class (h.classMap_const _)
    apply h.implication_class ((h.classMap_second.pair h (h.classMap_first.comp h cp)).membership h (h.classMap_const _))
    apply h.exists_class
    exact h.class_conj (h.classMap_second.membership h (h.classMap_const _)) (h.class_conj
      ((h.classMap_second.pair h (h.classMap_first.comp h h.classMap_second)).membership h (h.classMap_const _))
      (cls ((h.classMap_first.comp h h.classMap_first).comp h cx) h.classMap_second))
  mono mp mq qp f q' m t := f q' m (P.trans _ m _ mq _ mp t qp)
  regular mp f q mq qp := by
    obtain ⟨s,ms,sq,d⟩ := f q mq qp
    obtain ⟨t,mt,ts,yes⟩ := d s ms (P.refl _ ms)
    exact ⟨t,mt,P.trans _ mt _ ms _ mq ts sq,yes⟩
  respects mp eq f q mq qp := by
    obtain ⟨t,mt,tq,yes⟩ := f q mq qp
    exact ⟨t,mt,tq,congr mt (P.forcesEq_mono mp mt (P.trans _ mt _ mq _ mp tq qp) eq) (mono mt mt (P.refl _ mt) yes)⟩

theorem Generic.val_regularName (A : M → M → Prop) (cls mono congr) (x : M) :
    g.val x ∈ g.classVal (P.regularName A cls mono congr) ↔ ∃ p ∈ G, A x p := by
  rw [g.mem_classVal]
  refine ⟨fun ⟨p,pg,hit⟩ => g.meets_below pg (cls (h.classMap_const x) h.classMap_id) hit,?_⟩
  rintro ⟨p,pg,m⟩
  exact ⟨p,pg,fun q mq qp => ⟨q,mq,P.refl _ mq,mono (g.typed pg) mq qp m⟩⟩

namespace ClassName
variable (P) (L : GlobalOrder h)

private def Least (a y p : M) := P.ForcesMem y a p ∧ ∀ z, L.lt z y → ∀ q, r q P.carrier → P.Le q p → ¬P.ForcesMem z a q

private theorem least_class {a y p : M → M} (ca : h.ClassMap a) (cy : h.ClassMap y) (cp : h.ClassMap p) :
    {v | Least P L (a v) (y v) (p v)} ∈ classes := by
  apply h.class_conj (P.forcesMem_class cy ca cp)
  apply allClass (h:=h)
  apply h.implication_class (L.definable h.classMap_second (h.classMap_first.comp h cy))
  apply h.all_mem_class (h.classMap_const _)
  let v := h.classMap_first.comp h h.classMap_first
  exact h.implication_class ((h.classMap_second.pair h (v.comp h cp)).membership h (h.classMap_const _))
    (h.class_neg (P.forcesMem_class (h.classMap_first.comp h h.classMap_second) (v.comp h ca) h.classMap_second))

private theorem least_mono {a y p q : M} (mp : r p P.carrier) (mq : r q P.carrier) (qp : P.Le q p)
    (l : Least P L a y p) : Least P L a y q := ⟨P.forcesMem_mono mp mq qp l.1,fun z lt t mt tq =>
      l.2 z lt t mt (P.trans _ mt _ mq _ mp tq qp)⟩

private theorem least_exists {a : M} (nonempty : ∃ z, g.member z (g.val a)) :
    ∃ y p, p ∈ G ∧ Least P L a y p := by
  obtain ⟨z,mz⟩ := nonempty
  obtain ⟨b,rfl⟩ := Quotient.exists_rep z
  obtain ⟨p,pg,mem⟩ := g.val_mem.1 mz
  have A : {v | ∃ y, Least P L a y v} ∈ classes := h.exists_class (least_class P L (h.classMap_const _) h.classMap_second h.classMap_first)
  obtain ⟨s,sg,y,yes⟩ := g.meets_below pg A (fun q mq qp => by
    let F (y : M) := ∃ t, r t P.carrier ∧ P.Le t q ∧ P.ForcesMem y a t
    have cF : {y | F y} ∈ classes := h.exists_class (h.class_conj (h.classMap_second.membership h (h.classMap_const _))
      (h.class_conj ((h.classMap_second.pair h (h.classMap_const _)).membership h (h.classMap_const _))
        (P.forcesMem_class h.classMap_first (h.classMap_const _) h.classMap_second)))
    obtain ⟨y,⟨t,mt,tq,yes⟩,small⟩ := L.minimum cF ⟨b,q,mq,P.refl _ mq,P.forcesMem_mono (g.typed pg) mq qp mem⟩
    exact ⟨t,mt,tq,y,yes,fun z lt u mu ut val => small _ ⟨u,mu,P.trans _ mu _ mt _ mq ut tq,val⟩ lt⟩)
  exact ⟨y,s,sg,yes⟩

private def Raw (w p : M) := ∃ a y, Least P L a y p ∧ P.ForcesEq w (P.orderedName a y) p

private theorem raw_class {w p : M → M} (cw : h.ClassMap w) (cp : h.ClassMap p) : {v | Raw P L (w v) (p v)} ∈ classes := by
  apply h.exists_class
  apply h.exists_class
  let b := h.classMap_first.comp h h.classMap_first
  let a := h.classMap_first.comp h h.classMap_second
  exact h.class_conj (least_class P L a h.classMap_second (b.comp h cp))
    (P.atomicEquality.definable (b.comp h cw) (orderedName_class a h.classMap_second) (b.comp h cp))

private theorem raw_mono {w p q : M} (mp : r p P.carrier) (mq : r q P.carrier) (qp : P.Le q p) :
    Raw P L w p → Raw P L w q := fun ⟨a,y,l,e⟩ => ⟨a,y,least_mono P L mp mq qp l,P.forcesEq_mono mp mq qp e⟩

private theorem raw_congr {u v p : M} (mp : r p P.carrier) (eq : P.ForcesEq u v p) :
    Raw P L u p → Raw P L v p := fun ⟨a,y,l,e⟩ => ⟨a,y,l,P.forcesEq_trans mp (P.forcesEq_symm mp eq) e⟩

def choice : P.ClassName := P.regularName (Raw P L) (fun x p => raw_class P L x p)
  (fun mp mq qp => raw_mono P L mp mq qp) (fun mp e => raw_congr P L mp e)

private theorem relation {x z : g.Extension} : Rel g.member (g.classVal (choice P L)) x z ↔
    ∃ a y p, p ∈ G ∧ Least P L a y p ∧ x=g.val a ∧ z=g.val y := by
  constructor
  · rintro ⟨w,m,ord⟩
    obtain ⟨s,rfl⟩ := Quotient.exists_rep w
    obtain ⟨p,pg,a,y,least,eq⟩ := (g.val_regularName _ _ _ _ s).1 m
    have e := g.val_eq.2 ⟨p,pg,eq⟩
    change OrderedPair g.member x z (g.val s) at ord
    have same := coordinates (e ▸ ord) (g.val_ordered a y)
    exact ⟨a,y,p,pg,least,same⟩
  · rintro ⟨a,y,p,pg,l,rfl,rfl⟩
    exact ⟨g.val (P.orderedName a y),(g.val_regularName _ _ _ _ _).2 ⟨p,pg,a,y,l,P.forcesEq_refl _ _ (g.typed pg)⟩,g.val_ordered a y⟩

theorem globalChoice : IsChoice g.member (g.classVal (choice P L)) := by
  intro x ne
  obtain ⟨a,rfl⟩ := Quotient.exists_rep x
  obtain ⟨y,p,pg,l⟩ := least_exists (g:=g) (P:=P) (L:=L) ne
  refine ⟨g.val y,g.val_mem.2 ⟨p,pg,l.1⟩,(relation (g:=g) (P:=P) (L:=L)).2 ⟨a,y,p,pg,l,rfl,rfl⟩,?_⟩
  intro z rel
  obtain ⟨b,v,q,qg,m,ab,rfl⟩ := (relation (g:=g) (P:=P) (L:=L)).1 rel
  have exclude {a b y v p q : M} (pg : p ∈ G) (qg : q ∈ G) (l : Least P L a y p) (m : Least P L b v q)
      (ab : g.val a=g.val b) : ¬L.lt v y := by
    intro lt
    have va : g.member (g.val v) (g.val a) := ab ▸ g.val_mem.2 ⟨q,qg,m.1⟩
    obtain ⟨s,sg,yes⟩ := g.val_mem.1 va
    obtain ⟨t,tg,tp,ts⟩ := g.dir pg sg
    exact l.2 v lt t (g.typed tg) tp (P.forcesMem_mono (g.typed sg) (g.typed tg) ts yes)
  exact congrArg g.val (((L.total v y).resolve_left (exclude pg qg l m ab)).resolve_right (exclude qg pg m l ab.symm))

include L in
theorem foundation (X : g.Extension) (ne : ∃ z, g.member z X) :
    ∃ y, g.member y X ∧ ∀ z, g.member z y → ¬g.member z X := by
  obtain ⟨a,rfl⟩ := Quotient.exists_rep X
  obtain ⟨y,p,pg,l⟩ := least_exists (g:=g) (P:=P) (L:=L) ne
  refine ⟨g.val y,g.val_mem.2 ⟨p,pg,l.1⟩,?_⟩
  intro z zy za
  obtain ⟨b,s,entry,_,rfl⟩ := g.member_val.1 zy
  obtain ⟨q,qg,yes⟩ := g.val_mem.1 za
  obtain ⟨t,tg,tp,tq⟩ := g.dir pg qg
  exact l.2 b (L.child _ _ _ entry) t (g.typed tg) tp (P.forcesMem_mono (g.typed qg) (g.typed tg) tq yes)

end ClassName
end
end Cotorsion.GBC.ForcingOrder
