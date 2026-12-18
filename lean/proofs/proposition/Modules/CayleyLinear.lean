import CayleySeries

namespace CayleySplit

open PowerSeries
open scoped PowerSeries BigOperators

noncomputable def R : ℝ⟦X⟧ := 1-4*X-8*X^2*B

theorem R_ne : R ≠ 0 := by
  intro h
  have hc := congrArg (constantCoeff : ℝ⟦X⟧ →+* ℝ) h
  simp [R] at hc

theorem R_square : R^2 = 1-8*X+8*X^2 := by
  unfold R
  have hc : (2:ℝ⟦X⟧)*C (1/2:ℝ) = 1 := by
    rw [← map_ofNat C 2,← map_mul]
    norm_num
  linear_combination -16*X^2*Bquad -8*X^2*hc

theorem Bderivative : R*(d⁄dX B) -4*B-8*X*B^2 = 0 := by
  have hd := congrArg (fun f : ℝ⟦X⟧ => d⁄dX f) Bquad
  have h4 : d⁄dX (4:ℝ⟦X⟧) = 0 := by
    rw [← map_ofNat C 4,derivative_C]
  simp only [map_sub,PowerSeries.derivative_C, Derivation.leibniz, derivative_X,
    h4, map_zero, smul_eq_mul, pow_two] at hd
  unfold R
  linear_combination hd

theorem Bode : X*(1-8*X+8*X^2)*(d⁄dX B) + (2-12*X+8*X^2)*B-1 = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left R_ne
  have hD := Bderivative
  have hR := R_square
  have hc : (2:ℝ⟦X⟧)*C (1/2:ℝ) = 1 := by
    rw [← map_ofNat C 2,← map_mul]
    norm_num
  unfold R at *
  linear_combination X*(1-8*X+8*X^2)*hD - 2*(4*X-1)*Bquad - (4*X-1)*hc

theorem Bode_expanded :
    (d⁄dX B)*X-8*((d⁄dX B)*X^2)+8*((d⁄dX B)*X^3) +2*B-12*(B*X)+8*(B*X^2)-1 = 0 := by
  linear_combination Bode

theorem b_one : b 1 = 4*b 0 := by
  have h := congrArg (coeff 1) Bode_expanded
  simp only [map_add,map_sub,map_zero,coeff_ofNat_mul,coeff_mul_X_pow',coeff_one,coeff_derivative,
    coeff_succ_mul_X,B,coeff_mk] at h
  norm_num at h
  linarith

theorem b_recurrence (n : ℕ) :
    ((n:ℝ)+4)*b (n+2) = (8*(n:ℝ)+20)*b (n+1)-8*((n:ℝ)+1)*b n := by
  have h := congrArg (coeff (n+2)) Bode_expanded
  simp only [map_add,map_sub,map_zero,coeff_ofNat_mul,coeff_mul_X_pow',coeff_one,coeff_derivative,
    coeff_succ_mul_X,B,coeff_mk] at h
  cases n with
  | zero => norm_num at h ⊢; linarith
  | succ n => simp at h; push_cast at *; nlinarith

end CayleySplit
