import IndirectMultipliers.CountMoments
import IndirectMultipliers.CountChannel
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

/-! Poisson saturated-count bias identities in the manuscript. -/

namespace IndirectMultipliers.CountBias

open scoped NNReal
open ProbabilityTheory

noncomputable def expectedClipped (r : ℝ≥0) (L : ℕ) : ℝ :=
  ∑' n : ℕ, (min L n : ℝ) * poissonPMFReal r n

noncomputable def expectedExcess (r : ℝ≥0) (L : ℕ) : ℝ :=
  ∑' n : ℕ, ((n - L : ℕ) : ℝ) * poissonPMFReal r n

noncomputable def tailProbability (r : ℝ≥0) (L : ℕ) : ℝ :=
  ∑' n : ℕ, if L ≤ n then poissonPMFReal r n else 0

noncomputable def expectedAbove (r : ℝ≥0) (L : ℕ) : ℝ :=
  ∑' n : ℕ, if L < n then (n : ℝ) * poissonPMFReal r n else 0

private theorem clipped_summable (r : ℝ≥0) (L : ℕ) :
    Summable (fun n : ℕ => (min L n : ℝ) * poissonPMFReal r n) := by
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      poissonPMFReal_nonneg
  · intro n
    exact mul_le_mul_of_nonneg_right
      (min_le_right (L : ℝ) (n : ℝ)) poissonPMFReal_nonneg
  · exact CountMoments.poisson_mean_summable r

private theorem excess_summable (r : ℝ≥0) (L : ℕ) :
    Summable (fun n : ℕ => ((n - L : ℕ) : ℝ) * poissonPMFReal r n) := by
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg
  · intro n
    exact mul_le_mul_of_nonneg_right
      (show ((n - L : ℕ) : ℝ) ≤ (n : ℝ) by
        exact_mod_cast Nat.sub_le n L) poissonPMFReal_nonneg
  · exact CountMoments.poisson_mean_summable r

private theorem tail_summable (r : ℝ≥0) (L : ℕ) :
    Summable (fun n : ℕ => if L ≤ n then poissonPMFReal r n else 0) := by
  apply Summable.of_nonneg_of_le
  · intro n
    split_ifs <;> first | exact poissonPMFReal_nonneg | exact le_rfl
  · intro n
    split_ifs <;> first | exact le_rfl | exact poissonPMFReal_nonneg
  · exact (poissonPMFRealSum r).summable

private theorem above_summable (r : ℝ≥0) (L : ℕ) :
    Summable (fun n : ℕ => if L < n then (n : ℝ) * poissonPMFReal r n else 0) := by
  apply Summable.of_nonneg_of_le
  · intro n
    split_ifs <;> first | exact mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg | exact le_rfl
  · intro n
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (Nat.cast_nonneg _) poissonPMFReal_nonneg
  · exact CountMoments.poisson_mean_summable r

theorem tail_probability_nonneg (r : ℝ≥0) (L : ℕ) :
    0 ≤ tailProbability r L := by
  unfold tailProbability
  apply tsum_nonneg
  intro n
  split_ifs <;> first | exact poissonPMFReal_nonneg | exact le_rfl

theorem tail_probability_le_one (r : ℝ≥0) (L : ℕ) :
    tailProbability r L ≤ 1 := by
  have hterm (n : ℕ) :
      (if L ≤ n then poissonPMFReal r n else 0) ≤ poissonPMFReal r n := by
    split_ifs <;> first | exact le_rfl | exact poissonPMFReal_nonneg
  have hle := (tail_summable r L).tsum_le_tsum hterm
    (poissonPMFRealSum r).summable
  simpa [tailProbability, (poissonPMFRealSum r).tsum_eq] using hle

theorem expected_excess_identity (r : ℝ≥0) (L : ℕ) :
    (r : ℝ) - expectedClipped r L = expectedExcess r L := by
  have hterm (n : ℕ) :
      (n : ℝ) * poissonPMFReal r n -
        (min L n : ℝ) * poissonPMFReal r n =
      ((n - L : ℕ) : ℝ) * poissonPMFReal r n := by
    have hcast : (n : ℝ) - (min L n : ℝ) = ((n - L : ℕ) : ℝ) := by
      by_cases h : L ≤ n
      · have hr : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
        simp [min_eq_left hr, Nat.cast_sub h]
      · have hn : n ≤ L := le_of_lt (lt_of_not_ge h)
        have hr : (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hn
        simp [min_eq_right hr, Nat.sub_eq_zero_of_le hn]
    rw [← sub_mul, hcast]
  have hsum := Summable.tsum_sub (CountMoments.poisson_mean_summable r)
    (clipped_summable r L)
  simp_rw [hterm] at hsum
  rw [CountMoments.poisson_mean] at hsum
  exact hsum.symm

theorem expected_above_eq_rate_tail (r : ℝ≥0) (L : ℕ) :
    expectedAbove r L = (r : ℝ) * tailProbability r L := by
  let f : ℕ → ℝ := fun n =>
    if L < n then (n : ℝ) * poissonPMFReal r n else 0
  have hsum := (above_summable r L).tsum_eq_zero_add
  have hzero : f 0 = 0 := by simp [f]
  have hshift (n : ℕ) :
      f (n + 1) = (r : ℝ) *
        (if L ≤ n then poissonPMFReal r n else 0) := by
    dsimp [f]
    by_cases h : L ≤ n
    · have hp : L < n + 1 := Nat.lt_succ_iff.mpr h
      simp only [if_pos hp, if_pos h]
      simpa using CountMoments.poisson_shift r n
    · have hn : ¬ L < n + 1 := by omega
      simp [hn, h]
  rw [show (fun n => f (n + 1)) =
      (fun n => (r : ℝ) * (if L ≤ n then poissonPMFReal r n else 0)) by
        funext n; exact hshift n] at hsum
  simp only [Nat.cast_zero, zero_mul, ite_self, zero_add] at hsum
  have hscaled := (HasSum.mul_left (r : ℝ) (tail_summable r L).hasSum).tsum_eq
  simpa [expectedAbove, tailProbability, f] using hsum.trans hscaled

theorem expected_excess_le_rate_tail (r : ℝ≥0) (L : ℕ) :
    expectedExcess r L ≤ (r : ℝ) * tailProbability r L := by
  have hterm (n : ℕ) :
      ((n - L : ℕ) : ℝ) * poissonPMFReal r n ≤
        if L < n then (n : ℝ) * poissonPMFReal r n else 0 := by
    by_cases h : L < n
    · simp only [if_pos h]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le n L) poissonPMFReal_nonneg
    · have hn : n ≤ L := le_of_not_gt h
      simp [hn, h]
  have hle := (excess_summable r L).tsum_le_tsum hterm (above_summable r L)
  change expectedExcess r L ≤ expectedAbove r L at hle
  rw [expected_above_eq_rate_tail] at hle
  exact hle

end IndirectMultipliers.CountBias
