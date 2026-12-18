import CayleyCode

namespace CayleySplit

theorem rank_le {n : ℕ} (w : Original n) : w.val.1 ≤ n := by
  have h := Fintype.card_le_of_surjective w.val.2 w.2.1
  simpa using h

def encoding {n : ℕ} (w : Original n) : Fin (n+1) × (Fin n → Fin (n+1)) :=
  (⟨w.val.1,by have := rank_le w; omega⟩,
    fun i => ⟨(w.val.2 i).val,by have := rank_le w; have := (w.val.2 i).isLt; omega⟩)

theorem encoding_inj {n : ℕ} : Function.Injective (@encoding n) := by
  intro x y h
  rcases x with ⟨⟨k,f⟩,hf⟩
  rcases y with ⟨⟨l,g⟩,hg⟩
  have hk : k=l := congrArg (fun a => a.1.val) h
  subst l
  have he : f=g := by
    funext i
    apply Fin.ext
    exact congrArg (fun a => (a.2 i).val) h
  subst g
  rfl

instance originalFinite (n : ℕ) : Finite (Original n) :=
  Finite.of_injective encoding encoding_inj

instance wordFinite (n : ℕ) : Finite (Word n) := Finite.of_equiv (Original n) (wordEquiv n)

theorem zero_word_rank (w : Word 0) : w.val.1=0 := by
  have hn : w.val.2=[] := List.length_eq_zero_iff.mp w.2.1
  exact covers_empty (hn ▸ w.2.2.1)

theorem pos_word_rank {n : ℕ} (hn : 0<n) (w : Word n) : 0<w.val.1 := by
  by_contra! h
  have hn' : w.val.1=0 := by omega
  have he := covers_zero (hn' ▸ w.2.2.1)
  have := w.2.1
  simp [he] at this
  omega

def onlyOne (n : ℕ) : Word n := by
  let k := if n=0 then 0 else 1
  let w := List.replicate n 0
  have hcov : Covers k w := by
    intro a
    by_cases h : n=0 <;> simp [w,k,h,List.mem_replicate] <;> omega
  have hav : Avoid w := by
    intro a b c hca hab hbad
    have ha := hbad.mem (show a∈[a,b,c] by simp)
    have hb := hbad.mem (show b∈[a,b,c] by simp)
    simp [w,List.mem_replicate] at ha hb
    omega
  exact ⟨(k,w),by simp [w],hcov,hav⟩

theorem rankOne_unique {n : ℕ} (hn : 0<n) (w : Word n) (h : w.val.1=1) : w=onlyOne n := by
  apply Subtype.ext
  apply Prod.ext
  · simp [onlyOne,hn.ne',h]
  · change w.val.2 = List.replicate n 0
    apply List.eq_replicate_iff.mpr
    refine ⟨w.2.1,?_⟩
    intro a ha
    have hh := (w.2.2.1 a).mp ha
    omega

theorem onlyOne_rank {n : ℕ} (hn : 0<n) : (onlyOne n).val.1=1 := by simp [onlyOne,hn.ne']

theorem word_zero_card : Nat.card (Word 0) = 1 := by
  haveI : Unique (Word 0) := ⟨⟨onlyOne 0⟩,fun w => by
    apply Subtype.ext
    apply Prod.ext
    · exact zero_word_rank w
    · exact List.length_eq_zero_iff.mp w.2.1⟩
  exact Nat.card_unique

abbrev Flags (p q : ℕ) := {b : Bool × Bool // validFlags p q b.1 b.2}

instance flagsDecidable (p q : ℕ) (b : Bool × Bool) : Decidable (validFlags p q b.1 b.2) := by
  unfold validFlags
  infer_instance

theorem flags_card (p q : ℕ) :
    Nat.card (Flags p q) = if q=0 then 1 else if p=0 then 2 else if q=1 then 3 else 4 := by
  have compare (p' q' : ℕ) (h : ∀ b : Bool × Bool, validFlags p q b.1 b.2 ↔ validFlags p' q' b.1 b.2) :
      Nat.card (Flags p q) = Nat.card (Flags p' q') :=
    Nat.card_congr (Equiv.subtypeEquivRight h)
  by_cases hq : q=0
  · rw [if_pos hq]
    rw [compare 0 0 (by rintro ⟨a,b⟩; cases a <;> cases b <;> simp_all [validFlags])]
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [if_neg hq]
    by_cases hp : p=0
    · rw [if_pos hp]
      rw [compare 0 1 (by rintro ⟨a,b⟩; cases a <;> cases b <;> simp_all [validFlags])]
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    · rw [if_neg hp]
      by_cases hq1 : q=1
      · rw [if_pos hq1]
        rw [compare 1 1 (by rintro ⟨a,b⟩; cases a <;> cases b <;> simp_all [validFlags])]
        rw [Nat.card_eq_fintype_card]
        decide +kernel
      · rw [if_neg hq1]
        have hq2 : 2≤q := by omega
        rw [compare 1 2 (by rintro ⟨a,b⟩; cases a <;> cases b <;> simp_all [validFlags])]
        rw [Nat.card_eq_fintype_card]
        decide +kernel

end CayleySplit
