import Mathlib

open MeasureTheory Set intervalIntegral

namespace CayleySplit

noncomputable def radius : ℝ := 2*Real.sqrt 2
noncomputable def lo : ℝ := 4-radius
noncomputable def hi : ℝ := 4+radius
noncomputable def P (x : ℝ) : ℝ := 8-(x-4)^2

theorem radius_sq : radius^2=8 := by
  unfold radius
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem radius_pos : 0<radius := by unfold radius; positivity

theorem radius_lt_three : radius<3 := by nlinarith [radius_sq,radius_pos]

theorem lo_le_hi : lo ≤ hi := by unfold lo hi; linarith [radius_pos]

theorem one_lt_lo : 1<lo := by unfold lo; linarith [radius_lt_three]

theorem P_lo : P lo=0 := by unfold P lo; nlinarith [radius_sq]
theorem P_hi : P hi=0 := by unfold P hi; nlinarith [radius_sq]

theorem P_pos {x : ℝ} (hx : x ∈ Ioo lo hi) : 0<P x := by
  have hx₁ : -radius<x-4 := by unfold lo at hx; linarith [hx.1]
  have hx₂ : x-4<radius := by unfold hi at hx; linarith [hx.2]
  have hn := mul_pos (sub_pos.mpr hx₂) (by linarith : 0<radius+(x-4))
  unfold P
  nlinarith [radius_sq]

theorem P_continuous : Continuous P := by unfold P; fun_prop

theorem P_deriv (x : ℝ) : HasDerivAt P (-2*(x-4)) x := by
  unfold P
  convert (hasDerivAt_const x (8:ℝ)).sub (((hasDerivAt_id x).sub_const 4).pow 2) using 1
  · funext t; simp [id_eq]
  · simp [id_eq]

theorem weight_deriv {x : ℝ} (hx : x∈Ioo lo hi) :
    HasDerivAt (fun t => P t * Real.sqrt (P t)) (-3*(x-4)*Real.sqrt (P x)) x := by
  have hp := P_pos hx
  have hd := P_deriv x
  have hs := hd.sqrt hp.ne'
  have hsq := Real.sq_sqrt hp.le
  have hspos : 0<Real.sqrt (P x) := Real.sqrt_pos.2 hp
  convert hd.mul hs using 1
  field_simp
  rw [hsq]
  ring

noncomputable def I (n : ℕ) : ℝ :=
  ∫ t in lo..hi, t^n * Real.sqrt (P t)

theorem integrable_I (n : ℕ) : IntervalIntegrable (fun t => t^n*Real.sqrt (P t)) volume lo hi :=
  (((continuous_id.pow n).mul (Real.continuous_sqrt.comp P_continuous))).intervalIntegrable _ _

theorem I_one : I 1=4*I 0 := by
  have hc : Continuous (fun t => P t*Real.sqrt (P t)) :=
    P_continuous.mul (Real.continuous_sqrt.comp P_continuous)
  have hc' : Continuous (fun t => -3*(t-4)*Real.sqrt (P t)) := by unfold P; fun_prop
  have h := integral_eq_sub_of_hasDerivAt_of_le lo_le_hi hc.continuousOn
    (fun t ht => weight_deriv ht) (hc'.intervalIntegrable lo hi)
  rw [P_lo,P_hi] at h
  have he (t : ℝ) : -3*(t-4)*Real.sqrt (P t) =
      -3*(t^1*Real.sqrt (P t))+12*(t^0*Real.sqrt (P t)) := by ring
  simp_rw [he] at h
  rw [intervalIntegral.integral_add ((integrable_I 1).const_mul _) ((integrable_I 0).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  change -3 * I 1 + 12 * I 0 = _ at h
  norm_num at h
  linarith

theorem I_recurrence (n : ℕ) :
    ((n:ℝ)+4)*I (n+2)=(8*(n:ℝ)+20)*I (n+1)-8*((n:ℝ)+1)*I n := by
  have hc : Continuous (fun t => t^(n+1)*(P t*Real.sqrt (P t))) :=
    (continuous_id.pow _).mul (P_continuous.mul (Real.continuous_sqrt.comp P_continuous))
  let f' : ℝ→ℝ := fun t =>
    -((n:ℝ)+4)*(t^(n+2)*Real.sqrt (P t)) +
      (8*(n:ℝ)+20)*(t^(n+1)*Real.sqrt (P t)) -
      8*((n:ℝ)+1)*(t^n*Real.sqrt (P t))
  have hderiv (x : ℝ) (hx : x ∈ Ioo lo hi) :
      HasDerivAt (fun t => t^(n+1)*(P t*Real.sqrt (P t))) (f' x) x := by
    have h := ((hasDerivAt_id x).pow (n+1)).mul (weight_deriv hx)
    convert h using 1
    · rfl
    change f' x = ((n+1:ℕ):ℝ)*x^(n+1-1)*1*(P x*Real.sqrt (P x)) + x^(n+1)*(-3*(x-4)*Real.sqrt (P x))
    unfold f' P
    simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one,id_eq,mul_one,pow_succ]
    ring
  have hc' : Continuous f' := by unfold f' P; fun_prop
  have h := integral_eq_sub_of_hasDerivAt_of_le lo_le_hi hc.continuousOn hderiv
    (hc'.intervalIntegrable lo hi)
  rw [P_lo,P_hi] at h
  unfold f' at h
  rw [intervalIntegral.integral_sub
    (((integrable_I (n+2)).const_mul _).add ((integrable_I (n+1)).const_mul _))
    ((integrable_I n).const_mul _), intervalIntegral.integral_add
    ((integrable_I (n+2)).const_mul _) ((integrable_I (n+1)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  change -((n:ℝ)+4)*I (n+2)+(8*(n:ℝ)+20)*I (n+1)-
    8*((n:ℝ)+1)*I n = _ at h
  norm_num at h
  linarith

end CayleySplit
