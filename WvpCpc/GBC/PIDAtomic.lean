import WvpCpc.GBC.PIDIdeal
import WvpCpc.GBC.ForcingBelow
import WvpCpc.GBC.WilsonRank

namespace Cotorsion.GBC.ForcingOrder
open Wilson InverseSystem.Material
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable (P : ForcingOrder h)
noncomputable section

/-- Every active entry on the left can locally be matched by an entry on the right. -/
def Forth (K : M → M → M → Prop) (p a b : M) := ∀ x q z,
  r (h.opair x q) a → r q P.carrier → r z P.carrier → P.Le z p → P.Le z q →
  ∃ t, r t P.carrier ∧ P.Le t z ∧ ∃ y s, r (h.opair y s) b ∧ r s P.carrier ∧ P.Le t s ∧ K x y t

private theorem forth_class {K : M → M → M → M → Prop}
    (cK : ∀ {a b t v : M → M}, h.ClassMap a → h.ClassMap b → h.ClassMap t → h.ClassMap v → {i | K (v i) (a i) (b i) (t i)} ∈ classes)
    {v p a b : M → M} (cv : h.ClassMap v) (cp : h.ClassMap p) (ca : h.ClassMap a) (cb : h.ClassMap b) :
    {i | P.Forth (K (v i)) (p i) (a i) (b i)} ∈ classes := by
  let C := {i | K (h.first i) (h.first (h.second i)) (h.first (h.second (h.second i))) (h.second (h.second (h.second i)))}
  let tail₂ := h.classMap_second.comp h h.classMap_second
  have cC : C ∈ classes := cK (h.classMap_second.comp h h.classMap_first) (tail₂.comp h h.classMap_first) (tail₂.comp h h.classMap_second) h.classMap_first
  let w := Expr.var (A:=ℕ)
  let le (i j : ℕ) : SetFormula 1 := .mem (.pair (w i) (w j)) (w 5)
  let test : SetFormula 1 := .pred 0 (.pair (w 0) (.pair (w 6) (.pair (w 10) (w 9))))
  let entry : SetFormula 1 := .ex 10 (.exIn 11 (w 4) (.conj (.mem (.pair (w 10) (w 11)) (w 3)) (.conj (le 9 11) test)))
  let find : SetFormula 1 := .exIn 9 (w 4) (.conj (le 9 8) entry)
  let cond : SetFormula 1 := (le 8 1).imp ((le 8 7).imp find)
  let φ : SetFormula 1 := .all 6 (.all 7 (.all 8 ((.mem (.pair (w 6) (w 7)) (w 2) : SetFormula 1).imp
    ((.mem (w 7) (w 4) : SetFormula 1).imp ((.mem (w 8) (w 4) : SetFormula 1).imp cond)))))
  let args : Fin 6 → M → M := ![v,p,a,b,fun _ => P.carrier,fun _ => P.order]
  have c := h.formula_class φ (K:=fun _ => C) (fun _ => cC) args (fun i => by fin_cases i <;> first | assumption | exact h.classMap_const _)
  convert c using 1
  ext i
  simp only [Forth,C,φ,cond,find,entry,test,le,w,args,SetFormula.exIn,SetFormula.interpret,SetTerm.interpret,Function.update,Matrix.cons_val_zero,
    Set.mem_setOf_eq,h.first_pair,h.second_pair,ForcingOrder.Le]
  constructor
  · intro F x q z e mq mz zp zq
    obtain ⟨t,mt,tz,y,s,f,ms,ts,k⟩ := F x q z e mq mz zp zq
    exact ⟨t,mt,tz,y,s,ms,f,ts,k⟩
  · intro F x q z e mq mz zp zq
    obtain ⟨t,mt,tz,y,s,ms,f,ts,k⟩ := F x q z e mq mz zp zq
    exact ⟨t,mt,tz,y,s,f,ms,ts,k⟩

private def height (V : RankData h) (a b : M) := h.unionPair (V.rank a) (V.rank b)
private theorem height_class (V : RankData h) {a b : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b) :
    h.ClassMap (fun i => height V (a i) (b i)) := h.classMap_unionPair (ca.comp h V.rank_class) (cb.comp h V.rank_class)

private theorem height_cases (V : RankData h) (a b : M) : height V a b = V.rank a ∨ height V a b = V.rank b := by
  have left (sub : SubsetOf r (V.rank b) (V.rank a)) : height V a b=V.rank a :=
    h.extensional _ _ (fun x => h.mem_unionPair.trans ⟨fun m => m.elim id (sub x),Or.inl⟩)
  have right (sub : SubsetOf r (V.rank a) (V.rank b)) : height V a b=V.rank b :=
    h.extensional _ _ (fun x => h.mem_unionPair.trans ⟨fun m => m.elim (sub x) id,Or.inr⟩)
  rcases h.ordinal_trichotomy (V.ordinal a) (V.ordinal b) with lt|eq|gt
  · exact Or.inr (right ((V.ordinal b).1 _ lt))
  · exact Or.inl (left (eq ▸ fun _ m => m))
  · exact Or.inl (left ((V.ordinal a).1 _ gt))

private theorem height_ord (V : RankData h) (a b : M) : OrdinalIn r (height V a b) :=
  (height_cases V a b).elim (fun e => e ▸ V.ordinal a) (fun e => e ▸ V.ordinal b)

private theorem child_rank (V : RankData h) {a x q : M} (mem : r (h.opair x q) a) : r (V.rank x) (V.rank a) := by
  have one : r x (h.upair x x) := h.mem_upair.2 (Or.inl rfl)
  have two : r (h.upair x x) (h.opair x q) := h.mem_upair.2 (Or.inl rfl)
  exact (V.ordinal a).1 _ (V.rank_mem mem) _ ((V.ordinal _).1 _ (V.rank_mem two) _ (V.rank_mem one))

private theorem child_height (V : RankData h) {a b x y q s : M} (ma : r (h.opair x q) a) (mb : r (h.opair y s) b) :
    r (height V x y) (height V a b) := (height_cases V x y).elim
  (fun e => e ▸ h.mem_unionPair.2 (Or.inl (child_rank V ma))) (fun e => e ▸ h.mem_unionPair.2 (Or.inr (child_rank V mb)))

private def lookup (V : RankData h) (hist a b p : M) :=
  r (h.opair (h.opair a b) p) (h.value hist (height V a b))

private theorem lookup_class (V : RankData h) {a b p f : M → M} (ca : h.ClassMap a) (cb : h.ClassMap b)
    (cp : h.ClassMap p) (cf : h.ClassMap f) : {i | lookup V (f i) (a i) (b i) (p i)} ∈ classes :=
  ((ca.pair h cb).pair h cp).membership h (cf.apply h (height_class V ca cb))

private def test (V : RankData h) : Set M := {v | let f := h.first v; let y := h.second v
  let a := h.first (h.first y); let b := h.second (h.first y); let p := h.second y
  P.Forth (lookup V f) p a b ∧ P.Forth (fun y x => lookup V f x y) p b a}

private theorem test_class (V : RankData h) : test P V ∈ classes := by
  let ab := h.classMap_second.comp h h.classMap_first
  let a := ab.comp h h.classMap_first
  let b := ab.comp h h.classMap_second
  let p := h.classMap_second.comp h h.classMap_second
  exact h.class_conj (forth_class P (K:=lookup V) (fun ca cb cp cf => lookup_class V ca cb cp cf) h.classMap_first p a b)
    (forth_class P (K:=fun f y x t => lookup V f x y t) (fun ca cb cp cf => lookup_class V cb ca cp cf) h.classMap_first p b a)

private def step (V : RankData h) (H : M) :=
  let L := V.level (h.successor (h.domain H))
  h.classSection (test_class P V) H (h.product (h.product L L) P.carrier)

private theorem step_class (V : RankData h) : h.ClassMap (step P V) := by
  let cl := (h.classMap_domain.comp h h.classMap_successor).comp h V.level_class
  exact h.classMap_classSection (test_class P V) h.classMap_id (h.classMap_product (h.classMap_product cl cl) (h.classMap_const _))

private theorem mem_step (V : RankData h) (H a b p : M) (ma : r a (V.level (h.successor (h.domain H))))
    (mb : r b (V.level (h.successor (h.domain H)))) (mp : r p P.carrier) :
    r (h.opair (h.opair a b) p) (step P V H) ↔
      P.Forth (lookup V H) p a b ∧ P.Forth (fun y x => lookup V H x y) p b a := by
  simp only [step,test,h.mem_classSection,h.pair_mem_product,Set.mem_setOf_eq,h.first_pair,h.second_pair,ma,mb,mp,and_self,true_and]

private theorem forth_congr {R S : M → M → M → Prop} {a b p : M}
    (eq : ∀ x q, r (h.opair x q) a → ∀ y s, r (h.opair y s) b → ∀ t, R x y t ↔ S x y t) :
    P.Forth R p a b ↔ P.Forth S p a b := by
  constructor <;> intro F x q z m mq mz zp zq <;> obtain ⟨t,mt,tz,y,s,ms,sP,ts,k⟩ := F x q z m mq mz zp zq
  · exact ⟨t,mt,tz,y,s,ms,sP,ts,(eq _ _ m _ _ ms t).1 k⟩
  · exact ⟨t,mt,tz,y,s,ms,sP,ts,(eq _ _ m _ _ ms t).2 k⟩

/-- The forcing relation for equality of material names. -/
structure AtomicEquality where
  eq : M → M → M → Prop
  definable : ∀ {a b p : M → M}, h.ClassMap a → h.ClassMap b → h.ClassMap p → {i | eq (a i) (b i) (p i)} ∈ classes
  unfold_eq : ∀ a b p, r p P.carrier → (eq a b p ↔ P.Forth eq p a b ∧ P.Forth (fun y x => eq x y) p b a)

theorem atomicEquality_exists : Nonempty P.AtomicEquality := by
  obtain ⟨V⟩ := rankData_exists h
  obtain ⟨F,cF,rec⟩ := ModelOps.ordinal_recursion h (step_class P V)
  let Q (a b p : M) := r (h.opair (h.opair a b) p) (F (height V a b))
  refine ⟨⟨Q,fun ca cb cp => ((ca.pair h cb).pair h cp).membership h ((height_class V ca cb).comp h cF),?_⟩⟩
  intro a b p mp
  let k := height V a b
  have ok := height_ord V a b
  obtain ⟨H,B,fH,ev,form⟩ := rec k ok
  have inside {x : M} (le : SubsetOf r (V.rank x) k) : r x (V.level (h.successor (h.domain H))) := by
    rw [h.domain_of_function fH]
    apply (V.mem_level (h.successor_ordinal ok)).2
    exact (h.mem_successor _ _).2 ((h.ordinal_subset (V.ordinal x) ok).1 le).symm
  have old {x y q s t : M} (ma : r (h.opair x q) a) (mb : r (h.opair y s) b) : lookup V H x y t ↔ Q x y t := by
    simp only [lookup,Q,ev _ (child_height V ma mb)]
  change r _ (F k) ↔ _
  rw [form,mem_step P V H _ _ _ (inside (fun _ m => h.mem_unionPair.2 (Or.inl m))) (inside (fun _ m => h.mem_unionPair.2 (Or.inr m))) mp]
  exact and_congr (forth_congr P (fun _ _ ma _ _ mb _ => old ma mb)) (forth_congr P (fun _ _ mb _ _ ma _ => old ma mb))

def atomicEquality : P.AtomicEquality := P.atomicEquality_exists.some

end
end Cotorsion.GBC.ForcingOrder
