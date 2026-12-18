import CayleyLinear
import CayleyJZero

namespace CayleySplit

theorem b_moment (n : ℕ) : b n = I n/(8*Real.pi) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [b_zero,I_zero]
      field_simp [Real.pi_ne_zero]
      <;> ring
    rcases n with _ | n
    · rw [b_one,b_zero,I_one,I_zero]
      field_simp [Real.pi_ne_zero]
      <;> ring
    have h₁ := b_recurrence n
    have h₂ := I_recurrence n
    rw [ih n (by omega),ih (n+1) (by omega)] at h₁
    apply (mul_left_cancel₀ (show (n:ℝ)+4 ≠ 0 by positivity))
    rw [h₁]
    field_simp [Real.pi_ne_zero]
    linarith

theorem ar_moment (n : ℕ) :
    ar n = (if n=0 then 1/2 else 0) + 1/4 + J n/(8*Real.pi) := by
  induction n with
  | zero =>
    rw [ar_zero,J_zero]
    simp
    field_simp [Real.pi_ne_zero]
    <;> ring
  | succ n ih =>
    have hb := b_moment n
    unfold b at hb
    have hJ := J_step n
    simp only [Nat.succ_ne_zero,ite_false,zero_add]
    rw [ih] at hb
    have hP : (8*Real.pi) ≠ 0 := by positivity
    rw [← hJ, sub_div] at hb
    linarith

end CayleySplit
