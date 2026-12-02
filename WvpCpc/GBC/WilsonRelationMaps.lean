import WvpCpc.GBC.WilsonRelations
import WvpCpc.GBC.WilsonExtender

namespace Cotorsion.GBC.Wilson.PowerPresentation
universe u
variable {M : Type u} {r : M → M → Prop} {classes : Set (Set M)} {h : Model r classes}
variable {N : NaturalNumbers h} {X Y C D : M}
noncomputable section

private abbrev Hom (N : NaturalNumbers h) (X Y C D : M) (f : Fin 3 → M) :=
  RelStructure.IsHom (structureOn N X C) (structureOn N Y D) f

private theorem image_tuple (f : Fin 3 → M) (i : Fin 11) (t : Fin 4 → M) :
    RelStructure.mapTuple h signature f i (h.tupleCode t) = h.tupleCode (fun j => h.value (f (signature i j)) (t j)) := by
  simp [RelStructure.mapTuple]

private theorem preserves {f : Fin 3 → M} (F : Hom N X Y C D f) (i : Fin 11) (t : Fin 4 → M)
    (ht : ∀ j, r (t j) (sorts N X (signature i j))) (p : test N X C t i) :
    test N Y D (fun j => h.value (f (signature i j)) (t j)) i := by
  have m := F.rel i _ ((tuple_mem N i t).2 ⟨ht,p⟩)
  rw [image_tuple] at m
  exact ((tuple_mem N i _).1 m).2

private theorem preserves_nat {f : Fin 3 → M} (F : Hom N X Y C D f) : ∀ n, r n N.set → h.value (f 0) n = n := by
  apply N.induction_class (P := {n | h.value (f 0) n = n}) ((Model.ClassMap.apply h (h.classMap_const _) h.classMap_id).equalizer h h.classMap_id)
  · exact preserves F 0 (fun _ => h.emptySet) (fun j => by fin_cases j <;> exact N.zero) rfl
  · intro n hn e
    change h.value (f 0) n = n at e
    have v := preserves F 1 ![n,h.successor n,n,n] (fun j => by fin_cases j <;> first | exact hn | exact N.succ hn) rfl
    exact v.trans (congrArg h.successor e)

private theorem preserves_selector {f : Fin 3 → M} (F : Hom N X Y C D f) {π : M} (hp : r π (N.words N.set)) :
    h.value (f 1) π = π := by
  obtain ⟨m,hm,dom⟩ := N.mem_words.1 hp
  have mπ := h.domain_of_function dom
  have h0 := N.zero
  have dm := preserves F 2 ![π,m,h.emptySet,h.emptySet] (fun j => by fin_cases j <;> assumption) mπ.symm
  have dm' : h.domain (h.value (f 1) π) = m := dm.symm.trans (preserves_nat F m hm)
  have fn := (N.word_domain (h.value_mem (F.func 1) hp)).2
  rw [dm'] at fn
  apply h.function_ext fn dom
  intro i hi
  have ni : r i N.set := N.ordinal.1 m hm _ hi
  have vi := h.value_mem dom hi
  have p := preserves F 3 ![π,i,h.value π i,h.emptySet] (fun j => by fin_cases j <;> assumption)
    (And.intro (mπ.symm ▸ hi) rfl)
  change _ ∧ h.value (f 0) (h.value π i) = h.value (h.value (f 1) π) (h.value (f 0) i) at p
  rw [preserves_nat F i ni,preserves_nat F _ vi] at p
  exact p.2.symm

theorem powerHom_of_relations {f : Fin 3 → M} (F : Hom N X Y C D f) (cx : SubsetOf r C X) :
    PowerHom h N X Y C D (f 2) := by
  have h0 := N.zero
  let W := N.words X
  have pow {A : M} (sub : SubsetOf r A W) : r A (h.powerSet W) := (h.mem_powerSet _ _).2 sub
  refine ⟨F.func 2,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A a B b
    have ha := pow a
    have hb := pow b
    have hc := pow (A := h.interSet A B) (fun _ hz => a _ (h.mem_interSet.1 hz).1)
    exact preserves F 4 ![A,B,h.interSet A B,h.emptySet] (fun j => by fin_cases j <;> assumption) rfl
  · intro A a
    have ha := pow a
    have hb := pow (A := h.diffSet W A) (fun _ hz => (h.mem_diffSet.1 hz).1)
    exact preserves F 5 ![A,h.diffSet W A,h.emptySet,h.emptySet] (fun j => by fin_cases j <;> assumption) rfl
  · intro n hn
    have hl := pow (N.level_sub_words (X := X) hn)
    have p := preserves F 6 ![n,h.functions n X,h.emptySet,h.emptySet] (fun j => by fin_cases j <;> assumption) rfl
    exact p.trans (congrArg (fun m => h.functions m Y) (preserves_nat F n hn))
  · intro n hn m hm π fn A a
    have fω := h.IsFunction_of_values fn (fun z hz => N.ordinal.1 n hn _ (h.value_mem fn hz))
    have hp := N.mem_words.2 ⟨m,hm,fω⟩
    have ha := pow (A := A) (fun _ hz => N.level_sub_words hm _ (a _ hz))
    have hb := pow (A := Word.pull h X n π A) (fun _ hz => N.mem_words.2 ⟨n,hn,((Word.mem_pull h).1 hz).1⟩)
    have dm := h.domain_of_function fn
    have p := preserves F 7 ![n,π,A,Word.pull h X n π A] (fun j => by fin_cases j <;> assumption)
      (And.intro (And.intro (dm.symm ▸ fn) (dm.symm ▸ a)) rfl)
    change _ ∧ h.value (f 2) (Word.pull h X n π A) = Word.pull h Y (h.value (f 0) n) (h.value (f 1) π) (h.value (f 2) A) at p
    simpa only [preserves_nat F n hn,preserves_selector F hp] using p.2
  · intro n hn A a
    have ha := pow (A := A) (fun _ hz => N.level_sub_words (N.succ hn) _ (a _ hz))
    have hb := pow (A := Word.bounded h X n A) (fun _ hz => N.mem_words.2 ⟨_,N.succ hn,((Word.mem_bounded h).1 hz).1⟩)
    have p := preserves F 8 ![n,A,Word.bounded h X n A,h.emptySet] (fun j => by fin_cases j <;> assumption) (And.intro a rfl)
    change _ ∧ h.value (f 2) (Word.bounded h X n A) = Word.bounded h Y (h.value (f 0) n) (h.value (f 2) A) at p
    simpa only [preserves_nat F n hn] using p.2
  · intro A a wf
    have ha := pow a
    exact preserves F 9 ![A,h.emptySet,h.emptySet,h.emptySet] (fun j => by fin_cases j <;> assumption) wf
  · have hc := pow (N.words_mono cx)
    exact preserves F 10 ![N.words C,h.emptySet,h.emptySet,h.emptySet] (fun j => by fin_cases j <;> assumption) rfl

def sortMaps (N : NaturalNumbers h) (f : M) : Fin 3 → M := ![h.identity N.set,h.identity (N.words N.set),f]

theorem sortMaps_unique {f : Fin 3 → M} (F : Hom N X Y C D f) : f = sortMaps N (f 2) := by
  funext i
  fin_cases i
  · exact h.function_ext (F.func 0) (h.identity_function _) (fun n hn => (preserves_nat F n hn).trans (h.identity_value hn).symm)
  · exact h.function_ext (F.func 1) (h.identity_function _) (fun x hx => (preserves_selector F hx).trans (h.identity_value hx).symm)
  · rfl

private theorem sortMaps_preserves {f : M} (H : PowerHom h N X Y C D f) (i : Fin 11) (t : Fin 4 → M)
    (ht : ∀ j, r (t j) (sorts N X (signature i j))) (p : test N X C t i) :
    test N Y D (fun j => h.value (sortMaps N f (signature i j)) (t j)) i := by
  have nat (x : M) (hx : r x N.set) := h.identity_value hx
  have sel (x : M) (hx : r x (N.words N.set)) := h.identity_value hx
  have sub (x : M) (hx : r x (h.powerSet (N.words X))) := (h.mem_powerSet _ _).1 hx
  fin_cases i
  · exact (nat _ (ht 0)).trans p
  · exact (nat _ (ht 1)).trans (p.trans (congrArg h.successor (nat _ (ht 0)).symm))
  · exact (nat _ (ht 1)).trans (p.trans (congrArg h.domain (sel _ (ht 0)).symm))
  · change r (h.value (h.identity _) _) (h.domain (h.value (h.identity _) _)) ∧
      h.value (h.identity _) _ = h.value (h.value (h.identity _) _) (h.value (h.identity _) _)
    rwa [nat _ (ht 1),sel _ (ht 0),nat _ (ht 2)]
  · exact (congrArg (h.value f) p).trans (H.inter _ (sub _ (ht 0)) _ (sub _ (ht 1)))
  · exact (congrArg (h.value f) p).trans (H.compl _ (sub _ (ht 0)))
  · exact (congrArg (h.value f) p).trans ((H.level _ (ht 0)).trans (congrArg (fun n => h.functions n Y) (nat _ (ht 0)).symm))
  · change (IsFunction r (h.domain (t 1)) (t 0) (t 1) ∧ SubsetOf r (t 2) (h.functions (h.domain (t 1)) X)) ∧ _ at p
    have hn := ht 0
    have hm := (N.word_domain (ht 1)).1
    have sm := H.map_mono p.1.2 (N.level_sub_words hm)
    rw [H.level _ hm] at sm
    change (IsFunction r (h.domain (h.value (h.identity _) _)) (h.value (h.identity _) _) (h.value (h.identity _) _) ∧
      SubsetOf r (h.value f _) (h.functions (h.domain (h.value (h.identity _) _)) Y)) ∧
      h.value f _ = Word.pull h Y (h.value (h.identity _) _) (h.value (h.identity _) _) (h.value f _)
    rw [sel _ (ht 1),nat _ (ht 0)]
    exact ⟨⟨p.1.1,sm⟩,(congrArg (h.value f) p.2).trans (H.pull _ hn _ hm _ p.1.1 _ p.1.2)⟩
  · change SubsetOf r (t 1) (h.functions (h.successor (t 0)) X) ∧ _ at p
    have hn := N.succ (ht 0)
    have sm := H.map_mono p.1 (N.level_sub_words hn)
    rw [H.level _ hn] at sm
    change SubsetOf r (h.value f _) (h.functions (h.successor (h.value (h.identity _) _)) Y) ∧
      h.value f _ = Word.bounded h Y (h.value (h.identity _) _) (h.value f _)
    rw [nat _ (ht 0)]
    exact ⟨sm,(congrArg (h.value f) p.2).trans (H.bounded _ (ht 0) _ p.1)⟩
  · exact H.wellFounded _ (sub _ (ht 0)) p
  · exact (congrArg (h.value f) p).trans H.point

theorem relations_of_powerHom {f : M} (H : PowerHom h N X Y C D f) : Hom N X Y C D (sortMaps N f) := by
  constructor
  · intro i
    fin_cases i
    · exact h.identity_function _
    · exact h.identity_function _
    · exact H.func
  · intro i t ht
    obtain ⟨v,_,rfl⟩ := (h.mem_tupleSet _ _).1 ((structureOn N X C).typed i t ht)
    have src := (tuple_mem N i v).1 ht
    rw [image_tuple,tuple_mem N i _]
    refine ⟨fun j => ?_,sortMaps_preserves H i v src.1 src.2⟩
    have q (k : Fin 3) : IsFunction r (sorts N X k) (sorts N Y k) (sortMaps N f k) := by
      fin_cases k
      · exact h.identity_function _
      · exact h.identity_function _
      · exact H.func
    exact h.value_mem (q _) (src.1 j)

end
end Cotorsion.GBC.Wilson.PowerPresentation
