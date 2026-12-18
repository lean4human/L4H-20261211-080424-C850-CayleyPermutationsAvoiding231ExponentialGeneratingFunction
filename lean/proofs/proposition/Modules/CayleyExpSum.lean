import CayleyMatchMoments

open MeasureTheory Set intervalIntegral Filter
open scoped Topology

namespace CayleySplit

noncomputable def density (t : ℝ) : ℝ := Real.sqrt (P t)/(t-1)

theorem density_cont : ContinuousOn density (uIcc lo hi) := by
  unfold density
  apply (Real.continuous_sqrt.comp P_continuous).continuousOn.div (by fun_prop)
  intro t ht
  rw [uIcc_of_le lo_le_hi] at ht
  linarith [ht.1,one_lt_lo]

theorem density_meas : Measurable density := by unfold density P; fun_prop

theorem J_eq (n : ℕ) : J n = ∫ t in lo..hi, t^n*density t := by
  unfold J density
  apply intervalIntegral.integral_congr
  intro t ht
  ring

theorem sum_exp_mul_density (x : ℝ) :
    HasSum (fun n : ℕ => (x^n/(n.factorial:ℝ))*J n)
      (∫ t in lo..hi, Real.exp (t*x)*density t) := by
  let F (n : ℕ) (t : ℝ) : ℝ := (t*x)^n/(n.factorial:ℝ)*density t
  let bound (n : ℕ) (t : ℝ) : ℝ := |t*x|^n/(n.factorial:ℝ)*|density t|
  have hexp (u : ℝ) : HasSum (fun n : ℕ => u^n/(n.factorial:ℝ)) (Real.exp u) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u
  have hs (t : ℝ) : HasSum (fun n => bound n t) (Real.exp (|t*x|) * (|density t|)) :=
    (hexp (|t*x|)).mul_right (|density t|)
  have hbint : IntervalIntegrable (fun t => ∑' n, bound n t) volume lo hi := by
    have he : (fun t => ∑' n, bound n t) = fun t => Real.exp (|t*x|) * (|density t|) :=
      funext fun t => (hs t).tsum_eq
    rw [he]
    exact (show ContinuousOn (fun t => Real.exp (|t*x|) * (|density t|)) (uIcc lo hi) from
      (by fun_prop : ContinuousOn (fun t => Real.exp (|t*x|)) (uIcc lo hi)).mul density_cont.abs).intervalIntegrable
  have hg := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a:=lo) (b:=hi) (μ:=volume) (F:=F) (f:=fun t => Real.exp (t*x)*density t) bound
    (fun n => by
      have hm : Measurable (F n) := by
        unfold F
        exact (by fun_prop : Measurable (fun t : ℝ => (t*x)^n/(n.factorial:ℝ))).mul density_meas
      exact hm.aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t _ => by
      unfold F bound
      rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (by positivity : (0:ℝ)≤n.factorial)])
    (Eventually.of_forall fun t _ => (hs t).summable) hbint
    (Eventually.of_forall fun t _ => (hexp (t*x)).mul_right (density t))
  have he (n : ℕ) : (∫ t in lo..hi, F n t) = (x^n/(n.factorial:ℝ))*J n := by
    rw [J_eq,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    unfold F
    rw [mul_pow]
    ring
  simpa only [he] using hg

theorem sum_egf (x : ℝ) :
    HasSum (fun n : ℕ => ar n*x^n/(n.factorial:ℝ))
      (1/2 + Real.exp x/4 + 1/(8*Real.pi)*(∫ t in lo..hi, Real.exp (t*x)*density t)) := by
  have h0 : HasSum (fun n : ℕ => if n=0 then (1/2:ℝ) else 0) (1/2) := hasSum_ite_eq (0:ℕ) (1/2:ℝ)
  have h1 : HasSum (fun n : ℕ => (1/4:ℝ)*(x^n/(n.factorial:ℝ))) (Real.exp x/4) := by
    convert (NormedSpace.expSeries_div_hasSum_exp x).mul_left (1/4:ℝ) using 1
    rw [← Real.exp_eq_exp_ℝ]
    ring
  have h2 := (sum_exp_mul_density x).mul_left (1/(8*Real.pi))
  have hsum := (h0.add h1).add h2
  convert hsum using 1
  funext n
  rw [ar_moment]
  by_cases hn : n=0
  · subst n
    simp
    ring
  · simp [hn]
    ring

end CayleySplit
