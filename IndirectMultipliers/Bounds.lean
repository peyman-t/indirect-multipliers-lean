import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace IndirectMultipliers.Bounds

/-- The algebraic identity behind the two-price quadratic regret bound. -/
theorem two_point_square_identity (x a b : ℝ) :
    ((x - a) ^ 2 + (x - b) ^ 2) / 2 =
      (x - (a + b) / 2) ^ 2 + (a - b) ^ 2 / 4 := by
  ring

/-- The elementary rational envelope in the adaptive-scale KL argument. -/
theorem rational_envelope (t : ℝ) (ht : 0 ≤ t) :
    t / (1 + t ^ 2 / 24) ≤ Real.sqrt 6 := by
  have hs : 0 ≤ Real.sqrt (6 : ℝ) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hd : 0 < 1 + t ^ 2 / 24 := by positivity
  have hsq : 0 ≤ Real.sqrt (6 : ℝ) * (t - 2 * Real.sqrt 6) ^ 2 :=
    mul_nonneg hs (sq_nonneg _)
  have hpoly : t ≤ Real.sqrt 6 * (1 + t ^ 2 / 24) := by
    nlinarith [hsq]
  exact (div_le_iff₀ hd).2 (by nlinarith [hpoly])

/-- Positive terms in the power series give the cubic lower bound. -/
theorem sinh_cubic_lower (x : ℝ) (hx : 0 ≤ x) :
    x + x ^ 3 / 6 ≤ Real.sinh x := by
  have hsum := (Real.hasSum_sinh x).summable.sum_le_tsum (Finset.range 2)
    (by intro i hi; positivity)
  have htwo : (∑ i ∈ Finset.range 2,
      x ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) =
      x + x ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.sinh_eq_tsum x]
  rw [← htwo]
  exact hsum

/-- The hyperbolic-sine denominator bound in the adaptive-scale KL proof. -/
theorem two_sinh_half_lower (t : ℝ) (ht : 0 ≤ t) :
    t + t ^ 3 / 24 ≤ 2 * Real.sinh (t / 2) := by
  have h := sinh_cubic_lower (t / 2) (by linarith)
  nlinarith [h]

/-- The scale-independent numerical bound used after the KL/χ² algebra. -/
theorem sinh_information_envelope (t : ℝ) (ht : 0 < t) :
    t ^ 2 / (2 * Real.sinh (t / 2)) ≤ Real.sqrt 6 := by
  have hlow := two_sinh_half_lower t (le_of_lt ht)
  have hbase : 0 < t + t ^ 3 / 24 := by positivity
  have hstep : t ^ 2 / (2 * Real.sinh (t / 2)) ≤
      t ^ 2 / (t + t ^ 3 / 24) :=
    div_le_div_of_nonneg_left (sq_nonneg t) hbase hlow
  have heq : t ^ 2 / (t + t ^ 3 / 24) =
      t / (1 + t ^ 2 / 24) := by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hden : 1 + t ^ 2 / 24 ≠ 0 := by positivity
    field_simp
    ring
  calc
    t ^ 2 / (2 * Real.sinh (t / 2)) ≤
        t ^ 2 / (t + t ^ 3 / 24) := hstep
    _ = t / (1 + t ^ 2 / 24) := heq
    _ ≤ Real.sqrt 6 := rational_envelope t (le_of_lt ht)


end IndirectMultipliers.Bounds
