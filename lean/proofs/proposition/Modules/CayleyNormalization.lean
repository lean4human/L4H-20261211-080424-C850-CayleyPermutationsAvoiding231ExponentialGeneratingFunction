import CayleyMoments

open MeasureTheory Set intervalIntegral

namespace CayleySplit

noncomputable def angleMap (x : ℝ) : ℝ := 4+radius*Real.sin x

theorem angle_lo : angleMap (-(Real.pi/2)) = lo := by
  simp [angleMap,lo]
  ring

theorem angle_hi : angleMap (Real.pi/2) = hi := by simp [angleMap,hi]

theorem angle_deriv (x : ℝ) :
    HasDerivAt angleMap (radius*Real.cos x) x := by
  unfold angleMap
  exact ((Real.hasDerivAt_sin x).const_mul radius).const_add 4

theorem angle_cos (x : ℝ) (hx : x∈uIcc (-(Real.pi/2)) (Real.pi/2)) :
    0≤Real.cos x := by
  rw [uIcc_of_le (by linarith [Real.pi_pos])] at hx
  exact Real.cos_nonneg_of_mem_Icc hx

theorem angle_sqrt (x : ℝ) (hx : x∈uIcc (-(Real.pi/2)) (Real.pi/2)) :
    Real.sqrt (P (angleMap x)) = radius*Real.cos x := by
  have h : P (angleMap x) = (radius*Real.cos x)^2 := by
    unfold P angleMap
    have htrig := Real.sin_sq_add_cos_sq x
    have hr := radius_sq
    linear_combination -radius^2*htrig - hr
  rw [h,Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg radius_pos.le (angle_cos x hx))]

theorem I_zero : I 0 = 4*Real.pi := by
  unfold I
  simp only [pow_zero,one_mul]
  have h := intervalIntegral.integral_comp_mul_deriv
    (a:= -(Real.pi/2)) (b:=Real.pi/2) (f:=angleMap) (f':=fun x => radius*Real.cos x)
    (g:=fun t => Real.sqrt (P t))
    (fun x _ => angle_deriv x) (by fun_prop) (Real.continuous_sqrt.comp P_continuous)
  rw [angle_lo,angle_hi] at h
  rw [← h]
  have he : (∫ x in -(Real.pi/2)..Real.pi/2,
      (Real.sqrt ∘ P ∘ angleMap) x*(radius*Real.cos x)) =
      ∫ x in -(Real.pi/2)..Real.pi/2, 8*Real.cos x^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change Real.sqrt (P (angleMap x))*(radius*Real.cos x) = _
    rw [angle_sqrt x hx]
    nlinarith [radius_sq]
  change (∫ x in -(Real.pi/2)..Real.pi/2,
    (Real.sqrt ∘ P ∘ angleMap) x*(radius*Real.cos x)) = _
  rw [he,intervalIntegral.integral_const_mul,integral_cos_sq]
  simp
  ring

noncomputable def J (n : ℕ) : ℝ :=
  ∫ t in lo..hi, t^n*Real.sqrt (P t)/(t-1)

theorem J_integrable (n : ℕ) : IntervalIntegrable (fun t => t^n*Real.sqrt (P t)/(t-1)) volume lo hi := by
  have hc : ContinuousOn (fun t => t^n*Real.sqrt (P t)/(t-1)) (uIcc lo hi) := by
    apply (((continuous_id.pow n).mul (Real.continuous_sqrt.comp P_continuous)).continuousOn).div
      (by fun_prop)
    intro x hx
    rw [uIcc_of_le lo_le_hi] at hx
    linarith [hx.1,one_lt_lo]
  exact hc.intervalIntegrable

theorem J_step (n : ℕ) : J (n+1)-J n = I n := by
  unfold J I
  rw [← intervalIntegral.integral_sub (J_integrable (n+1)) (J_integrable n)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le lo_le_hi] at hx
  have hne : x-1≠0 := by linarith [hx.1,one_lt_lo]
  change x^(n+1)*Real.sqrt (P x)/(x-1) - x^n*Real.sqrt (P x)/(x-1) = x^n*Real.sqrt (P x)
  rw [pow_succ]
  field_simp

end CayleySplit
