import CayleyNormalization

open MeasureTheory Set intervalIntegral

namespace CayleySplit

theorem angle_denom_pos (x : ℝ) : 0<3+radius*Real.sin x := by
  have hl := Real.neg_one_le_sin x
  have h := mul_le_mul_of_nonneg_left hl radius_pos.le
  linarith [radius_lt_three]

theorem sin_twice_arctan (u : ℝ) :
    Real.sin (2*Real.arctan u) = 2*u/(1+u^2) := by
  rw [Real.sin_two_mul, Real.sin_arctan,Real.cos_arctan]
  have hp : 0<1+u^2 := by positivity
  have hsq := Real.sq_sqrt hp.le
  have hs : 0<Real.sqrt (1+u^2) := Real.sqrt_pos.2 hp
  field_simp
  rw [hsq]

theorem inverse_angle_integral :
    (∫ x in -(Real.pi/2)..Real.pi/2, 1/(3+radius*Real.sin x)) = Real.pi := by
  let F : ℝ→ℝ := fun u => 2*Real.arctan u
  have hc : Continuous (fun x => 1/(3+radius*Real.sin x)) := by
    apply continuous_const.div (by fun_prop)
    intro x
    exact (angle_denom_pos x).ne'
  have hd (u : ℝ) : HasDerivAt F (2/(1+u^2)) u := by
    unfold F
    convert (Real.hasDerivAt_arctan u).const_mul 2 using 1
    ring
  have h := intervalIntegral.integral_comp_mul_deriv
    (a:=(-1:ℝ)) (b:=1) (f:=F) (f':=fun u => 2/(1+u^2))
    (g:=fun x => 1/(3+radius*Real.sin x))
    (fun u _ => hd u) (by exact (continuous_const.div (by fun_prop) (fun u : ℝ => by positivity : ∀ u : ℝ, 1+u^2≠0)).continuousOn) hc
  have hF₁ : F (-1) = -(Real.pi/2) := by simp [F,Real.arctan_neg,Real.arctan_one]; ring
  have hF₂ : F 1 = Real.pi/2 := by simp [F,Real.arctan_one]; ring
  rw [hF₁,hF₂] at h
  rw [← h]
  have hr (u : ℝ) : (1/(3+radius*Real.sin (F u)))*(2/(1+u^2)) =
      6/(1+(3*u+radius)^2) := by
    have hn := (angle_denom_pos (F u)).ne'
    have hn' : (1+u^2:ℝ) ≠ 0 := by positivity
    have hn'' : (1+(3*u+radius)^2:ℝ) ≠ 0 := by positivity
    unfold F at *
    rw [sin_twice_arctan] at *
    have hq : 3*(1+u^2)+radius*2*u ≠ 0 := by
      have he : (3+radius*(2*u/(1+u^2)))*(1+u^2) = 3*(1+u^2)+radius*2*u := by
        field_simp
      rw [← he]
      exact mul_ne_zero hn hn'
    field_simp [hn',hn'',hq]
    nlinarith [radius_sq]
  have he :
    (∫ u in (-1:ℝ)..1, ((fun x => 1/(3+radius*Real.sin x)) ∘ F) u*(2/(1+u^2))) =
    ∫ u in (-1:ℝ)..1, 6/(1+(3*u+radius)^2) :=
    intervalIntegral.integral_congr (fun u _ => hr u)
  rw [he]
  have hc' : Continuous (fun u : ℝ => 6/(1+(3*u+radius)^2)) :=
    continuous_const.div (by fun_prop) (fun u => by positivity)
  have hd' (u : ℝ) : HasDerivAt (fun u : ℝ => 2*Real.arctan (3*u+radius))
      (6/(1+(3*u+radius)^2)) u := by
    have h₁ := ((hasDerivAt_id u).const_mul 3).add_const radius
    have h₂ := ((Real.hasDerivAt_arctan (3*u+radius)).comp u h₁).const_mul 2
    convert h₂ using 1
    simp [id_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd' u) (hc'.intervalIntegrable _ _)]
  have hp : 0<3+radius := by linarith [radius_pos]
  have hinv : radius-3=-(3+radius)⁻¹ := by
    field_simp [hp.ne']
    nlinarith [radius_sq]
  have hb : 3*(-1:ℝ)+radius=radius-3 := by ring
  rw [hb,hinv,Real.arctan_neg,Real.arctan_inv_of_pos hp]
  ring

theorem J_zero : J 0=2*Real.pi := by
  unfold J
  simp only [pow_zero,one_mul]
  have hc : ContinuousOn (fun t => Real.sqrt (P t)/(t-1))
      (angleMap '' uIcc (-(Real.pi/2)) (Real.pi/2)) := by
    apply (Real.continuous_sqrt.comp P_continuous).continuousOn.div (by fun_prop)
    rintro _ ⟨x,hx,rfl⟩
    have h := angle_denom_pos x
    unfold angleMap
    linarith
  have h := intervalIntegral.integral_comp_mul_deriv'
    (a:= -(Real.pi/2)) (b:=Real.pi/2) (f:=angleMap) (f':=fun x => radius*Real.cos x)
    (g:=fun t => Real.sqrt (P t)/(t-1))
    (fun x _ => angle_deriv x) (by fun_prop) hc
  rw [angle_lo,angle_hi] at h
  rw [←h]
  have he : (∫ x in -(Real.pi/2)..Real.pi/2,
      ((fun t => Real.sqrt (P t)/(t-1)) ∘ angleMap) x*(radius*Real.cos x)) =
      ∫ x in -(Real.pi/2)..Real.pi/2, 3-radius*Real.sin x-1/(3+radius*Real.sin x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    change Real.sqrt (P (angleMap x))/(angleMap x-1)*(radius*Real.cos x) = _
    rw [angle_sqrt x hx]
    have hp := angle_denom_pos x
    unfold angleMap
    have hEq : 4+radius*Real.sin x-1=3+radius*Real.sin x := by ring
    rw [hEq]
    field_simp [hp.ne']
    have ht := Real.sin_sq_add_cos_sq x
    linear_combination radius^2*ht+radius_sq
  rw [he]
  have h₁ : Continuous fun x => radius*Real.sin x := by fun_prop
  have h₂ : Continuous fun x => 1/(3+radius*Real.sin x) :=
    continuous_const.div (by fun_prop) (fun x => (angle_denom_pos x).ne')
  rw [intervalIntegral.integral_sub
      ((continuous_const.intervalIntegrable _ _).sub (h₁.intervalIntegrable _ _)) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (h₁.intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_sin,
    inverse_angle_integral]
  simp
  ring

end CayleySplit
