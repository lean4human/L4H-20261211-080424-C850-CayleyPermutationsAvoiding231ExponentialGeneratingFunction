import Target
import CayleyExpSum

open MeasureTheory Set intervalIntegral

theorem wishpool_solution : wishpool_target_prop := by
  intro x
  have h := CayleySplit.sum_egf x
  have hcount (n : ℕ) : CayleySplit.ar n =
      (Nat.card (CayleySplit.Original n):ℝ) := by
    unfold CayleySplit.ar CayleySplit.a
    rw [CayleySplit.counts_eq]
    norm_num
  simp only [hcount] at h
  convert h using 1
  rw [intervalIntegral.integral_of_le CayleySplit.lo_le_hi]
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
  simp only [CayleySplit.lo,CayleySplit.hi,CayleySplit.radius,CayleySplit.density,CayleySplit.P,mul_div_assoc]
