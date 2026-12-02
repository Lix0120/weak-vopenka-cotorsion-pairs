import WvpCpc.GBC.CountableGraphCategory
import WvpCpc.GBC.NaturalPairing

namespace Cotorsion.GBC.Wilson.NaturalNumbers
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)
noncomputable section

def RealCode (U : M) := ∃ f : M → M, h.ClassMap f ∧ (∀ x, r x U → SubsetOf r (f x) N.set) ∧
  ∀ x, r x U → ∀ y, r y U → f x=f y → x=y

theorem RealCode.injection {U : M} (c : N.RealCode U) : ∃ f, Injection h U (h.powerSet N.set) f := by
  obtain ⟨c,cc,sub,inj⟩ := c
  obtain ⟨_,f,ff,ev,_⟩ := cc.onSet h U
  exact ⟨f,h.IsFunction_of_values ff (fun x hx => ev x hx ▸ (h.mem_powerSet _ _).2 (sub x hx)),fun x hx y hy e => inj _ hx _ hy ((ev x hx).symm.trans (e.trans (ev y hy)))⟩

theorem RealCode.sub {U V : M} (c : N.RealCode U) (sub : SubsetOf r V U) : N.RealCode V := by
  obtain ⟨f,fc,ran,inj⟩ := c
  exact ⟨f,fc,fun x hx => ran _ (sub _ hx),fun x hx y hy => inj _ (sub _ hx) _ (sub _ hy)⟩

theorem realCode_power_nat : N.RealCode (h.powerSet N.set) :=
  ⟨id,h.classMap_id,fun _ hx => (h.mem_powerSet _ _).1 hx,fun _ _ _ _ e => e⟩

theorem realCode_power_square : N.RealCode (h.powerSet (h.product N.set N.set)) := by
  refine ⟨h.classImage N.pair_class,h.classMap_classImage N.pair_class h.classMap_id,?_,?_⟩
  · intro x hx t ht
    obtain ⟨p,hp,rfl⟩ := (h.mem_classImage N.pair_class _ _).1 ht
    exact N.pair_mem (((h.mem_powerSet _ _).1 hx) _ hp)
  · intro x hx y hy e
    have sub (x y : M) (hx : r x (h.powerSet (h.product N.set N.set))) (hy : r y (h.powerSet (h.product N.set N.set)))
        (e : h.classImage N.pair_class x=h.classImage N.pair_class y) : SubsetOf r x y := by
      intro t ht
      obtain ⟨p,hp,eq⟩ := (h.mem_classImage N.pair_class y _).1 (e ▸ (h.mem_classImage N.pair_class x _).2 ⟨t,ht,rfl⟩)
      exact (N.pair_injective ((h.mem_powerSet _ _).1 hy _ hp) ((h.mem_powerSet _ _).1 hx _ ht) eq) ▸ hp
    exact h.extensional _ _ (fun t => ⟨sub x y hx hy e t,sub y x hy hx e.symm t⟩)

private def tag (k x : M) := N.pair (h.opair k x)
private theorem tag_class (k : M) : h.ClassMap (N.tag k) := ((h.classMap_const k).pair h h.classMap_id).comp h N.pair_class
private theorem tag_mem {k x : M} (hk : r k N.set) (hx : r x N.set) : r (N.tag k x) N.set :=
  N.pair_mem (h.pair_mem_product.2 ⟨hk,hx⟩)
private theorem tag_inj {k l x y : M} (hk : r k N.set) (hl : r l N.set) (hx : r x N.set) (hy : r y N.set)
    (e : N.tag k x=N.tag l y) : k=l ∧ x=y :=
  h.opair_inj (N.pair_injective (h.pair_mem_product.2 ⟨hk,hx⟩) (h.pair_mem_product.2 ⟨hl,hy⟩) e)

private theorem recover_tag {U V k l x : M} (hk : r k N.set) (hl : r l N.set) (ne : k≠l) (su : SubsetOf r U N.set) (sv : SubsetOf r V N.set) (hx : r x N.set) :
    r (N.tag k x) (h.unionPair (h.classImage (N.tag_class k) U) (h.classImage (N.tag_class l) V)) ↔ r x U := by
  rw [h.mem_unionPair]
  constructor
  · rintro (u|v)
    · obtain ⟨y,hy,eq⟩ := (h.mem_classImage _ _ _).1 u
      exact (N.tag_inj hk hk (su _ hy) hx eq).2 ▸ hy
    · obtain ⟨y,hy,eq⟩ := (h.mem_classImage _ _ _).1 v
      exact (ne (N.tag_inj hl hk (sv _ hy) hx eq).1.symm).elim
  · exact fun hx => Or.inl ((h.mem_classImage _ _ _).2 ⟨x,hx,rfl⟩)

private def join (A B : M) := h.unionPair (h.classImage (N.tag_class h.emptySet) A) (h.classImage (N.tag_class (h.successor h.emptySet)) B)

private theorem join_sub {A B : M} (ha : SubsetOf r A N.set) (hb : SubsetOf r B N.set) : SubsetOf r (N.join A B) N.set := by
  intro t ht
  rcases h.mem_unionPair.1 ht with a|b
  · obtain ⟨x,hx,rfl⟩ := (h.mem_classImage _ _ _).1 a
    exact N.tag_mem N.zero (ha _ hx)
  · obtain ⟨x,hx,rfl⟩ := (h.mem_classImage _ _ _).1 b
    exact N.tag_mem (N.succ N.zero) (hb _ hx)

private theorem join_inj {A B C D : M} (a : SubsetOf r A N.set) (b : SubsetOf r B N.set) (c : SubsetOf r C N.set) (d : SubsetOf r D N.set)
    (e : N.join A B=N.join C D) : A=C ∧ B=D := by
  have ne : h.emptySet ≠ h.successor h.emptySet := by
    intro eq
    have m : r h.emptySet (h.successor h.emptySet) := (h.mem_successor _ _).2 (Or.inl rfl)
    rw [← eq] at m
    exact h.not_mem_empty _ m
  have left (U V : M) (u : SubsetOf r U N.set) (v : SubsetOf r V N.set) (x : M) (hx : r x N.set) :
      r (N.tag h.emptySet x) (N.join U V) ↔ r x U :=
    N.recover_tag N.zero (N.succ N.zero) ne u v hx
  have right (U V : M) (u : SubsetOf r U N.set) (v : SubsetOf r V N.set) (x : M) (hx : r x N.set) :
      r (N.tag (h.successor h.emptySet) x) (N.join U V) ↔ r x V := by
    have q := N.recover_tag (N.succ N.zero) N.zero ne.symm v u hx
    simpa only [join,h.mem_unionPair,or_comm] using q
  have ext (A C : M) (a : SubsetOf r A N.set) (c : SubsetOf r C N.set) (ab : ∀ x, r x N.set → (r x A ↔ r x C)) :=
    h.extensional A C (fun x => ⟨fun hx => (ab x (a _ hx)).1 hx,fun hx => (ab x (c _ hx)).2 hx⟩)
  constructor
  · apply ext _ _ a c
    intro x hx
    exact (left A B a b x hx).symm.trans (e.symm ▸ left C D c d x hx)
  · apply ext _ _ b d
    intro x hx
    exact (right A B a b x hx).symm.trans (e.symm ▸ right C D c d x hx)

theorem RealCode.product {A B : M} (ca : N.RealCode A) (cb : N.RealCode B) : N.RealCode (h.product A B) := by
  obtain ⟨f,cf,fs,fi⟩ := ca
  obtain ⟨g,cg,gs,gi⟩ := cb
  refine ⟨fun p => N.join (f (h.first p)) (g (h.second p)),h.classMap_unionPair
    (h.classMap_classImage _ (h.classMap_first.comp h cf)) (h.classMap_classImage _ (h.classMap_second.comp h cg)),?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := h.mem_product.1 hz
    simpa only [h.first_pair,h.second_pair] using N.join_sub (fs _ hx) (gs _ hy)
  · intro p hp q hq e
    obtain ⟨a,ha,b,hb,rfl⟩ := h.mem_product.1 hp
    obtain ⟨c,hc,d,hd,rfl⟩ := h.mem_product.1 hq
    simp only [h.first_pair,h.second_pair] at e
    obtain ⟨ac,bd⟩ := N.join_inj (fs _ ha) (gs _ hb) (fs _ hc) (gs _ hd) e
    exact congrArg₂ h.opair (fi _ ha _ hc ac) (gi _ hb _ hd bd)

end
end Cotorsion.GBC.Wilson.NaturalNumbers

namespace Cotorsion.GBC.BoundedGraph
open InverseSystem.Material Wilson
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes} (N : NaturalNumbers h)

theorem objects_realCode : N.RealCode (objects h N.set) :=
  (N.realCode_power_nat.product N N.realCode_power_square).sub N (fun _ m => ((mem_objects h).1 m).1)

theorem arrows_realCode : N.RealCode (arrows h N.set) :=
  ((objects_realCode N).product N ((objects_realCode N).product N N.realCode_power_square)).sub N
    (arrows_subset h N.set)

/-- The set of arrows in the category of coded countable graphs has cardinal at most the continuum in the model. -/
theorem arrows_le_continuum : ∃ f, Injection h (arrows h N.set) (h.powerSet N.set) f :=
  (arrows_realCode N).injection N

end Cotorsion.GBC.BoundedGraph
