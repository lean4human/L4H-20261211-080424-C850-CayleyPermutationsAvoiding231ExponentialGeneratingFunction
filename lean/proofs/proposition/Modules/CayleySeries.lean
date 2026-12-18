import CayleyRecurrence

namespace CayleySplit

open PowerSeries
open scoped PowerSeries BigOperators

noncomputable def ar (n : ℕ) : ℝ := a n
noncomputable def A : ℝ⟦X⟧ := PowerSeries.mk ar
noncomputable def G : ℝ⟦X⟧ := PowerSeries.mk fun _ => 1

theorem ar_zero : ar 0=1 := by simp [ar,a_zero]
theorem ar_one : ar 1=1 := by simp [ar,a_one]

theorem ar_convolution (n : ℕ) (hn : 0<n) :
    ar (n+1) = 4 * (∑ i : Fin (n+1), ar i.val * ar (n-i.val)) -
      (∑ i : Fin (n+1), ar i.val) - 4*ar n + 1 := by
  unfold ar
  exact_mod_cast recurrence_convolution n hn

theorem geom_mul : (1-X)*G = (1 : ℝ⟦X⟧) := by
  ext n
  cases n with
  | zero => simp [G,sub_mul]
  | succ n =>
    simp [G,sub_mul,coeff_one,coeff_succ_X_mul]

theorem coeff_AA (n : ℕ) :
    coeff n (A*A) = ∑ i : Fin (n+1), ar i.val*ar (n-i.val) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A), Fin.sum_univ_eq_sum_range (fun i => ar i * ar (n-i))]
  simp [A]

theorem coeff_GA (n : ℕ) :
    coeff n (A*G) = ∑ i : Fin (n+1), ar i.val := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j G), Fin.sum_univ_eq_sum_range]
  simp [A,G]

theorem Aeq : A = 1+X+X*(4*(A*A)-A*G-4*A+G) := by
  ext n
  cases n with
  | zero =>
    simp [A,ar_zero]
  | succ n =>
    simp only [map_add,map_sub,coeff_succ_X_mul,coeff_AA,coeff_GA,coeff_mul_ofNat,
      coeff_one,coeff_X,Nat.succ_ne_zero,ite_false,zero_add]
    simp only [A,G,coeff_mk]
    cases n with
    | zero => simp [ar_zero,ar_one]
    | succ n =>
      simp
      change ar (n+1+1) = 4 * coeff (n+1) (A*A) - _ - 4*ar (n+1)+1
      rw [coeff_AA]
      exact ar_convolution (n+1) (by omega)

theorem Aquad :
    4*X*(1-X)*A^2-(1+4*X-4*X^2)*A+1+X-X^2 = (0 : ℝ⟦X⟧) := by
  have h := congrArg (fun f : ℝ⟦X⟧ => (1-X)*f) Aeq
  have hG := geom_mul
  calc
    4*X*(1-X)*A^2-(1+4*X-4*X^2)*A+1+X-X^2 =
      (1-X)*(1+X+X*(4*(A*A)-A*G-4*A+G))-(1-X)*A +
        X*(A-1)*((1-X)*G-1) := by ring
    _ = 0 := by rw [← h, hG]; ring

noncomputable def b (n : ℕ) : ℝ := ar (n+1)-ar n + (if n=0 then 1/2 else 0)
noncomputable def B : ℝ⟦X⟧ := PowerSeries.mk b

theorem b_zero : b 0=1/2 := by simp [b,ar_zero,ar_one]
theorem relB : X*B = (1-X)*A-1+C (1/2:ℝ)*X := by
  ext n
  cases n with
  | zero => simp [A,ar_zero,sub_mul]
  | succ n =>
    simp only [sub_mul,map_sub,map_add,coeff_succ_X_mul,one_mul,coeff_one,
      Nat.succ_ne_zero,ite_false,sub_zero,A,B,coeff_mk,coeff_C_mul,coeff_X]
    cases n <;> simp [b]

theorem Bquad :
    B - C (1/2:ℝ) -4*X*B-4*X^2*B^2 = (0 : ℝ⟦X⟧) := by
  have h := Aquad
  have hr := relB
  have hC : (2:ℝ⟦X⟧)*C (1/2:ℝ) = 1 := by
    rw [← map_ofNat C 2,← map_mul]
    norm_num
  have h' : X*(B-C (1/2:ℝ)-4*X*B-4*X^2*B^2) =
      -(1-X)*(4*X*(1-X)*A^2-(1+4*X-4*X^2)*A+1+X-X^2) := by
    calc
      X*(B-C (1/2:ℝ)-4*X*B-4*X^2*B^2) =
        (X*B)*(1-4*X)- X*C (1/2:ℝ)-4*X*(X*B)^2 := by ring
      _ = _ := by rw [hr]; linear_combination X^2 * (4*A*X-4*A-2*C (1/2:ℝ)*X-X+2) * hC
  rw [h,mul_zero] at h'
  apply PowerSeries.X_pow_mul_cancel (k:=1)
  simpa using h'

end CayleySplit
