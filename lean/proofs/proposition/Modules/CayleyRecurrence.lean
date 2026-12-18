import CayleyCount

namespace CayleySplit

open scoped BigOperators

noncomputable instance wordFintype (n : ℕ) : Fintype (Word n) := Fintype.ofFinite _

noncomputable def a (n : ℕ) : ℤ := Nat.card (Word n)

theorem a_zero : a 0 = 1 := by unfold a; rw [word_zero_card]; rfl

theorem a_card (n : ℕ) : a n = Fintype.card (Word n) := by
  simp [a,Nat.card_eq_fintype_card]

noncomputable def flagSum (p j : ℕ) : ℤ :=
  ∑ v : Word j, (Nat.card (Flags p v.val.1) : ℤ)

theorem flagSum_zero (p : ℕ) : flagSum p 0 = 1 := by
  classical
  unfold flagSum
  have h (v : Word 0) : Nat.card (Flags p v.val.1) = 1 := by
    rw [flags_card,zero_word_rank v]
    simp
  simp [h,← Nat.card_eq_fintype_card,word_zero_card]

theorem flagSum_pzero {j : ℕ} (hj : 0<j) : flagSum 0 j = 2*a j := by
  classical
  unfold flagSum
  have h (v : Word j) : Nat.card (Flags 0 v.val.1) = 2 := by
    rw [flags_card]
    simp [(pos_word_rank hj v).ne']
  simp only [h,Nat.cast_ofNat,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,a_card]
  ring

theorem flagSum_pos {p j : ℕ} (hp : 0<p) (hj : 0<j) :
    flagSum p j = 4*a j-1 := by
  classical
  unfold flagSum
  have h (v : Word j) :
      (Nat.card (Flags p v.val.1) : ℤ) = 4 - (if v = onlyOne j then 1 else 0) := by
    rw [flags_card]
    simp only [(pos_word_rank hj v).ne', hp.ne', ite_false]
    by_cases h1 : v.val.1=1
    · simp [h1,rankOne_unique hj v h1,onlyOne_rank hj]
    · have hne : v ≠ onlyOne j := by
        intro he
        apply h1
        rw [he,onlyOne_rank hj]
      simp [h1,hne]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,nsmul_eq_mul,a_card]
  ring

theorem code_sum (n : ℕ) :
    a (n+1) = ∑ i : Fin (n+1), ∑ u : Word i.val, flagSum u.val.1 (n-i.val) := by
  classical
  unfold a flagSum
  rw [code_card]
  change (Nat.card (Code n) : ℤ) = _
  rw [Nat.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro u _
  rw [Nat.card_sigma]
  push_cast
  rfl

theorem code_sum_case (n : ℕ) :
    a (n+1) =
      ∑ i : Fin (n+1),
        if i.val=n then a n
        else if i.val=0 then 2*a n
        else a i.val*(4*a (n-i.val)-1) := by
  classical
  rw [code_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val=n
  · simp [hi,flagSum_zero,a_card]
  · have hnp : 0<n-i.val := by have := i.isLt; omega
    by_cases hi0 : i.val=0
    · have hn : 0<n := by omega
      have hval : i.val=0 := hi0
      generalize i.val = k at *
      subst k
      have H (u : Word 0) : u.val.1=0 := zero_word_rank u
      simp only [hi,ite_false,ite_true,Nat.sub_zero,H,flagSum_pzero hn,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,word_zero_card,Nat.cast_one,one_mul]
    · simp only [hi,ite_false,hi0]
      have H (u : Word i.val) :
          flagSum u.val.1 (n-i.val) = 4*a (n-i.val)-1 :=
        flagSum_pos (pos_word_rank (Nat.pos_of_ne_zero hi0) u) hnp
      simp [H,a_card]
      ring


theorem a_one : a 1 = 1 := by
  simpa [a_zero] using code_sum_case 0

theorem recurrence_convolution (n : ℕ) (hn : 0<n) :
    a (n+1) = 4 * (∑ i : Fin (n+1), a i.val * a (n-i.val)) -
      (∑ i : Fin (n+1), a i.val) - 4*a n + 1 := by
  rw [code_sum_case]
  let last : Fin (n+1) := ⟨n, by omega⟩
  let first : Fin (n+1) := ⟨0, by omega⟩
  have hf (i : Fin (n+1)) :
      (if i.val=n then a n else if i.val=0 then 2*a n
        else a i.val*(4*a (n-i.val)-1)) =
      4*(a i.val*a (n-i.val))-a i.val -
       (if i=last then 2*a n else 0) -
       (if i=first then 2*a n-1 else 0) := by
    have hl : i=last ↔ i.val=n := by simp [Fin.ext_iff,last]
    have hz : i=first ↔ i.val=0 := by
      constructor
      · intro h
        exact congrArg Fin.val h
      · intro h
        exact Fin.ext h
    simp only [hl,hz]
    by_cases hn' : i.val=n
    · simp [hn',hn.ne',a_zero]
      ring
    · by_cases h0 : i.val=0
      · simp [hn',h0,a_zero,show 0 ≠ n by omega]
        ring
      · simp [hn',h0]
        ring
  simp only [hf,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  ring

end CayleySplit
