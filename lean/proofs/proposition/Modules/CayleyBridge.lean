import CayleySplit

namespace CayleySplit

theorem avoid_ofFn_iff {n k : ℕ} (f : Fin n → Fin k) :
    Avoid (List.ofFn fun i => (f i).val) ↔
      ¬ (∃ i j l : Fin n, i < j ∧ j < l ∧ f l < f i ∧ f i < f j) := by
  constructor
  · intro h ⟨i,j,l,hij,hjl,hli,hij'⟩
    let e : Fin 3 → Fin n := ![i,j,l]
    have he : StrictMono e := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [e] <;> omega
    have hs : [(f i).val,(f j).val,(f l).val].Sublist (List.ofFn fun i => (f i).val) := by
      apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
      let e' : Fin 3 ↪o Fin (List.ofFn fun i => (f i).val).length :=
        (OrderEmbedding.ofStrictMono e he).trans (Fin.castOrderIso (by simp)).toOrderEmbedding
      refine ⟨e', ?_⟩
      intro a
      fin_cases a <;> simp [e',e]
    exact h _ _ _ hli hij' hs
  · intro h a b c hca hab hbad
    obtain ⟨e,he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hbad
    let i : Fin n := ⟨(e ⟨0,by simp⟩).val, by simpa using (e ⟨0,by simp⟩).isLt⟩
    let j : Fin n := ⟨(e ⟨1,by simp⟩).val, by simpa using (e ⟨1,by simp⟩).isLt⟩
    let l : Fin n := ⟨(e ⟨2,by simp⟩).val, by simpa using (e ⟨2,by simp⟩).isLt⟩
    have hij : i < j := e.strictMono (by decide : (⟨0,by simp⟩ : Fin 3) < ⟨1,by simp⟩)
    have hjl : j < l := e.strictMono (by decide : (⟨1,by simp⟩ : Fin 3) < ⟨2,by simp⟩)
    have hi : a = (f i).val := by simpa [i,List.get_ofFn] using he ⟨0,by simp⟩
    have hj : b = (f j).val := by simpa [j,List.get_ofFn] using he ⟨1,by simp⟩
    have hl : c = (f l).val := by simpa [l,List.get_ofFn] using he ⟨2,by simp⟩
    exact h ⟨i,j,l,hij,hjl,by simpa [hi,hl] using hca,by simpa [hi,hj] using hab⟩

theorem covers_ofFn_iff {n k : ℕ} (f : Fin n → Fin k) :
    Covers k (List.ofFn fun i => (f i).val) ↔ Function.Surjective f := by
  constructor
  · intro h a
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ((h a.val).2 a.isLt)
    exact ⟨i,Fin.ext hi⟩
  · intro h a
    constructor
    · intro ha
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
      exact hi ▸ (f i).isLt
    · intro ha
      obtain ⟨i,hi⟩ := h ⟨a,ha⟩
      exact List.mem_ofFn.mpr ⟨i,congrArg Fin.val hi⟩


abbrev Original (n : ℕ) :=
  {w : (Σ k : ℕ, Fin n → Fin k) // Function.Surjective w.2 ∧
    ¬ (∃ i j l : Fin n, i < j ∧ j < l ∧ w.2 l < w.2 i ∧ w.2 i < w.2 j)}

abbrev Word (n : ℕ) :=
  {w : ℕ × List ℕ // w.2.length = n ∧ Covers w.1 w.2 ∧ Avoid w.2}

def toWord {n : ℕ} (w : Original n) : Word n :=
  ⟨(w.1.1, List.ofFn fun i => (w.1.2 i).val),
    by simp, (covers_ofFn_iff _).mpr w.2.1, (avoid_ofFn_iff _).mpr w.2.2⟩

def wordFn {n : ℕ} (w : Word n) (i : Fin n) : Fin w.1.1 :=
  ⟨w.1.2[i.val]'(by rw [w.2.1]; exact i.isLt),
    (w.2.2.1 _).mp (List.getElem_mem _)⟩

theorem ofFn_wordFn {n : ℕ} (w : Word n) :
    (List.ofFn fun i => (wordFn w i).val) = w.1.2 := by
  apply List.ext_getElem
  · simp [w.2.1]
  · intro i h₁ h₂
    simp [wordFn]

def toOriginal {n : ℕ} (w : Word n) : Original n :=
  ⟨⟨w.1.1, wordFn w⟩,
    (covers_ofFn_iff _).mp (by rw [ofFn_wordFn]; exact w.2.2.1),
    (avoid_ofFn_iff _).mp (by rw [ofFn_wordFn]; exact w.2.2.2)⟩

def wordEquiv (n : ℕ) : Original n ≃ Word n where
  toFun := toWord
  invFun := toOriginal
  left_inv w := by
    apply Subtype.ext
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      funext i
      apply Fin.ext
      simp [toWord,toOriginal,wordFn]
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ofFn_wordFn w

theorem counts_eq (n : ℕ) : Nat.card (Original n) = Nat.card (Word n) :=
  Nat.card_congr (wordEquiv n)

end CayleySplit
