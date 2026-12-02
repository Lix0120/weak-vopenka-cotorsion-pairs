import WvpCpc.GBC.WilsonWordExtension

namespace Cotorsion.GBC.Wilson
open InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (N : NaturalNumbers h)
namespace Term

def Agree (h : Model r classes) (n b a a' : M) := ∀ i, r i n → h.value a (h.value b i) = h.value a' (h.value b i)

def Supported (h : Model r classes) (I n b t : M) := ∀ a, r a I → ∀ a', r a' I → Agree h n b a a' → h.value t a = h.value t a'

def IsTerm (N : NaturalNumbers h) (X Y V t : M) := IsFunction r (h.functions Y X) V t ∧ ∃ n, r n N.set ∧
  ∃ b, IsFunction r n Y b ∧ Supported h (h.functions Y X) n b t

private theorem termSet_exists (X Y V : M) : ∃ T, ∀ t, r t T ↔ IsTerm N X Y V t := by
  let v := Expr.var (A:=ℕ)
  let agree : SetFormula 0 := .allIn 14 (v 10) (.eq (.app (v 12) (.app (v 11) (v 14))) (.app (v 13) (.app (v 11) (v 14))))
  let p : SetFormula 0 := .exIn 10 (v 1) (.ex 11 (.conj (AlgebraFormula.function.call [v 10,v 2,v 11])
    (.allIn 12 (v 3) (.allIn 13 (v 3) (agree.imp (.eq (.app (v 0) (v 12)) (.app (v 0) (v 13))))))))
  let σ (i : ℕ) : Expr (Fin 4) := .var (Fin.ofNat' 4 i)
  obtain ⟨T,mem⟩ := h.separate (p.compile σ) Fin.elim0 (fun i => Fin.elim0 i) ![N.set,Y,h.functions Y X] (h.functions (h.functions Y X) V)
  refine ⟨T,fun t => (mem t).trans ?_⟩
  rw [SetFormula.realize_compile h,h.mem_functions]
  simp only [p,agree,SetFormula.allIn,SetFormula.exIn,SetFormula.interpret,SetFormula.interpret_call,
    SetTerm.interpret,Function.update,v,GraphFormula.interpret_function,σ]
  rfl

noncomputable def termSet (X Y V : M) := (termSet_exists N X Y V).choose
theorem mem_termSet {X Y V t : M} : r t (termSet N X Y V) ↔ IsTerm N X Y V t := (termSet_exists N X Y V).choose_spec t

private theorem zeroWord (Y : M) : IsFunction r h.emptySet Y h.emptySet :=
  ⟨fun x hx => (h.not_mem_empty x hx).elim,fun x hx => (h.not_mem_empty x hx).elim⟩

theorem common_support {X Y V : M} {l : ℕ} (t : Fin l → M) (ht : ∀ i, IsTerm N X Y V (t i)) :
    ∃ n, r n N.set ∧ ∃ b, IsFunction r n Y b ∧ ∀ i, Supported h (h.functions Y X) n b (t i) := by
  induction l with
  | zero => exact ⟨_,N.zero,_,zeroWord Y,fun i => Fin.elim0 i⟩
  | succ l ih =>
    obtain ⟨n,hn,b,fb,st⟩ := (ht 0).2
    obtain ⟨m,hm,c,fc,st'⟩ := ih (fun i => t i.succ) (fun i => ht i.succ)
    obtain ⟨k,hk,nk,d,fd,p,j,fj,dj⟩ := N.combine hn fb hm fc
    refine ⟨k,hk,d,fd,fun i => Fin.cases ?_ (fun v => ?_) i⟩
    · exact fun a ha a' ha' ag => st a ha a' ha' (fun s hs => by simpa only [p s hs] using ag s (nk s hs))
    · exact fun a ha a' ha' ag => st' v a ha a' ha' (fun s hs => by simpa only [dj s hs] using ag (h.value j s) (h.value_mem fj hs))

noncomputable def const (I z : M) := h.table h.first h.classMap_first z I
theorem const_value {I z a : M} (ha : r a I) : h.value (const (h:=h) I z) a = z := by simp [const,h.table_val _ _ _ _ ha]
theorem const_class {I z : M → M} (i : h.ClassMap I) (a : h.ClassMap z) : h.ClassMap (fun x => const (h:=h) (I x) (z x)) :=
  Model.ClassMap.table_params h h.classMap_first a i

theorem const_term {X Y V z : M} (zv : r z V) : IsTerm N X Y V (const (h:=h) (h.functions Y X) z) := by
  obtain ⟨_,ft,_⟩ := h.table_function h.classMap_first z (h.functions Y X)
  exact ⟨h.IsFunction_of_values ft (fun _ ha => const_value ha ▸ zv),_,N.zero,_,zeroWord Y,
    fun _ ha _ ha' _ => (const_value ha).trans (const_value ha').symm⟩

/-- A set function of a finite family of terms gives a term. -/
theorem apply {X Y V W : M} {l : ℕ} (t : Fin l → M) (ht : ∀ i, IsTerm N X Y V (t i))
    (g : (Fin l → M) → M) (cg : h.ClassMap (fun a => g (fun i => h.value (t i) a)))
    (gw : ∀ a, r a (h.functions Y X) → r (g (fun i => h.value (t i) a)) W) :
    ∃ v, IsTerm N X Y W v ∧ ∀ a, r a (h.functions Y X) → h.value v a = g (fun i => h.value (t i) a) := by
  obtain ⟨_,v,fv,ev,_⟩ := cg.onSet h (h.functions Y X)
  obtain ⟨n,hn,b,fb,s⟩ := common_support N t ht
  refine ⟨v,⟨h.IsFunction_of_values fv (fun a ha => ev a ha ▸ gw a ha),n,hn,b,fb,?_⟩,ev⟩
  exact fun a ha a' ha' ag => (ev a ha).trans ((congrArg g (funext (fun i => s i a ha a' ha' ag))).trans (ev a' ha').symm)

end Term
end Cotorsion.GBC.Wilson
