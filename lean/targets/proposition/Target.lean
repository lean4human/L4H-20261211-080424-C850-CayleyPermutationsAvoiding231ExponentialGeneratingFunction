import Mathlib

def wishpool_target_prop : Prop :=
  let count (n : ℕ) : ℕ :=
    Nat.card {w : (Σ k : ℕ, Fin n → Fin k) //
      Function.Surjective w.2 ∧
        ¬ (∃ i j l : Fin n, i < j ∧ j < l ∧
          w.2 l < w.2 i ∧ w.2 i < w.2 j)}
  let radius : ℝ := 2 * Real.sqrt 2
  ∀ x : ℝ,
    HasSum (fun n : ℕ => (count n : ℝ) * x ^ n / (Nat.factorial n : ℝ))
      ((1 : ℝ) / 2 + Real.exp x / 4 +
        (1 / (8 * Real.pi)) *
          MeasureTheory.integral
            (MeasureTheory.Measure.restrict
              (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ)
              (Set.Icc (4 - radius) (4 + radius)))
            (fun t : ℝ => Real.exp (t * x) * Real.sqrt (8 - (t - 4) ^ 2) / (t - 1)))
