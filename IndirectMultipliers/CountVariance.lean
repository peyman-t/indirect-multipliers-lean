import IndirectMultipliers.WeightedVariance
import IndirectMultipliers.CountMoments
import IndirectMultipliers.CountBias
import Mathlib.Algebra.Order.Group.MinMax

/-! Variance contraction for the saturated Poisson count. -/

namespace IndirectMultipliers.CountVariance

open scoped NNReal
open ProbabilityTheory
open IndirectMultipliers.WeightedVariance
open IndirectMultipliers.CountBias

noncomputable def expectedClippedSecond (r : ℝ≥0) (L : ℕ) : ℝ :=
  ∑' n : ℕ, (min L n : ℝ) ^ 2 * poissonPMFReal r n

theorem raw_second_summable (r : ℝ≥0) :
    Summable (fun n : ℕ => (n : ℝ) ^ 2 * poissonPMFReal r n) := by
  have hfun : (fun n : ℕ => (n : ℝ) ^ 2 * poissonPMFReal r n) =
      (fun n : ℕ => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * poissonPMFReal r n +
        (n : ℝ) * poissonPMFReal r n) := by
    funext n
    cases n with
    | zero => norm_num
    | succ k =>
        simp only [Nat.succ_sub_one]
        push_cast
        ring
  rw [hfun]
  exact (CountMoments.poisson_second_factorial_summable r).add
    (CountMoments.poisson_mean_summable r)

private theorem clipped_first_summable (r : ℝ≥0) (L : ℕ) :
    Summable (fun n : ℕ => (min L n : ℝ) * poissonPMFReal r n) := by
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) poissonPMFReal_nonneg
  · intro n
    exact mul_le_mul_of_nonneg_right
      (min_le_right (L : ℝ) (n : ℝ)) poissonPMFReal_nonneg
  · exact CountMoments.poisson_mean_summable r

private theorem clipped_second_summable (r : ℝ≥0) (L : ℕ) :
    Summable (fun n : ℕ => (min L n : ℝ) ^ 2 * poissonPMFReal r n) := by
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (sq_nonneg _) poissonPMFReal_nonneg
  · intro n
    have hmin : (min L n : ℝ) ≤ (n : ℝ) :=
      min_le_right (L : ℝ) (n : ℝ)
    have hmin0 : 0 ≤ (min L n : ℝ) :=
      le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsq : (min L n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ hmin0 hmin 2
    exact mul_le_mul_of_nonneg_right hsq poissonPMFReal_nonneg
  · exact raw_second_summable r

private theorem clipped_sq_distance_le (r : ℝ≥0) (L n : ℕ) :
    ((min L n : ℝ) - min (L : ℝ) (r : ℝ)) ^ 2 ≤
      ((n : ℝ) - (r : ℝ)) ^ 2 := by
  have hLip := abs_min_sub_min_le_max
    (L : ℝ) (n : ℝ) (L : ℝ) (r : ℝ)
  have hLip' :
      |(min L n : ℝ) - min (L : ℝ) (r : ℝ)| ≤
        |(n : ℝ) - (r : ℝ)| := by
    simpa using hLip
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hLip' 2
  simpa only [sq_abs] using hsq

/-- `Var(min(L,C)) ≤ Var(C)=r` for a Poisson count of rate `r`. -/
theorem clipped_poisson_variance_le_rate (r : ℝ≥0) (L : ℕ) :
    expectedClippedSecond r L - (expectedClipped r L) ^ 2 ≤ (r : ℝ) := by
  let p : ℕ → ℝ := poissonPMFReal r
  let X : ℕ → ℝ := fun n => (n : ℝ)
  let Y : ℕ → ℝ := fun n => (min L n : ℝ)
  have hXmean : mean p X = (r : ℝ) := CountMoments.poisson_mean r
  have hpoint (n : ℕ) :
      (Y n - min (L : ℝ) (r : ℝ)) ^ 2 ≤ (X n - mean p X) ^ 2 := by
    rw [hXmean]
    exact clipped_sq_distance_le r L n
  have hv := variance_contraction p X Y (min (L : ℝ) (r : ℝ))
    (fun _ => poissonPMFReal_nonneg) (poissonPMFRealSum r).summable
    (poissonPMFRealSum r).tsum_eq
    (CountMoments.poisson_mean_summable r) (raw_second_summable r)
    (clipped_first_summable r L) (clipped_second_summable r L) hpoint
  have hraw : variance p X = (r : ℝ) := by
    simp only [variance, second, mean]
    rw [CountMoments.poisson_second_raw_moment, CountMoments.poisson_mean]
    ring
  rw [hraw] at hv
  exact hv

/-- Equation (countvar) for `qhat = min(L,C)/β`, with `C` Poisson of rate
`βq`. The left side is the second-moment definition of variance. -/
theorem clipped_price_variance_le (β q : ℝ) (L : ℕ)
    (hβ : 0 < β) (hq : 0 ≤ q) :
    let r : ℝ≥0 := ⟨β * q, mul_nonneg hβ.le hq⟩
    expectedClippedSecond r L / β ^ 2 -
        (expectedClipped r L / β) ^ 2 ≤ q / β := by
  let r : ℝ≥0 := ⟨β * q, mul_nonneg hβ.le hq⟩
  have hv := clipped_poisson_variance_le_rate r L
  have hdiv := div_le_div_of_nonneg_right hv (sq_nonneg β)
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hleft :
      (expectedClippedSecond r L - (expectedClipped r L) ^ 2) / β ^ 2 =
        expectedClippedSecond r L / β ^ 2 -
          (expectedClipped r L / β) ^ 2 := by
    field_simp
  have hright : ((r : ℝ) / β ^ 2) = q / β := by
    change β * q / β ^ 2 = q / β
    field_simp
    ring
  dsimp only
  rw [← hleft, ← hright]
  exact hdiv

end IndirectMultipliers.CountVariance
