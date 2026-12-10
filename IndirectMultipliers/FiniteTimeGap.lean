import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Final constant and step-size algebra for the expected saddle-gap bound. -/

namespace IndirectMultipliers.FiniteTimeGap

theorem sqrt_time_variance (τ V : ℝ) (hτ : 0 < τ) (hV : 0 ≤ V) :
    Real.sqrt (τ * V) / τ = Real.sqrt (V / τ) := by
  have hleft : 0 ≤ Real.sqrt (τ * V) / τ :=
    div_nonneg (Real.sqrt_nonneg _) hτ.le
  have hright : 0 ≤ Real.sqrt (V / τ) := Real.sqrt_nonneg _
  have hleftsq : (Real.sqrt (τ * V) / τ) ^ 2 = V / τ := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg hτ.le hV)]
    field_simp
    ring
  have hrightsq : (Real.sqrt (V / τ)) ^ 2 = V / τ :=
    Real.sq_sqrt (div_nonneg hV hτ.le)
  nlinarith

theorem gap_bound_algebra (τ D η G V b : ℝ)
    (hτ : 0 < τ) (hη : 0 < η) (hV : 0 ≤ V) :
    (D ^ 2 / (2 * η) + η * τ * G ^ 2 / 2 +
      τ * D * b + D * Real.sqrt (τ * V)) / τ =
        D ^ 2 / (2 * η * τ) + η * G ^ 2 / 2 +
          D * Real.sqrt (V / τ) + D * b := by
  have hroot : Real.sqrt (τ * V) = τ * Real.sqrt (V / τ) := by
    have h := sqrt_time_variance τ V hτ hV
    have h' := (div_eq_iff (ne_of_gt hτ)).mp h
    simpa [mul_comm] using h'
  rw [hroot]
  field_simp
  ring

/-- The manuscript's stated step-size substitution in the finite-time bound. -/
theorem gap_bound_optimal_step (τ D G V b : ℝ)
    (hτ : 0 < τ) (hD : 0 < D) (hG : 0 < G) (hV : 0 ≤ V) :
    D ^ 2 / (2 * (D / (G * Real.sqrt τ)) * τ) +
      (D / (G * Real.sqrt τ)) * G ^ 2 / 2 +
      D * Real.sqrt (V / τ) + D * b =
        D * (G + Real.sqrt V) / Real.sqrt τ + D * b := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hsq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
  rw [Real.sqrt_div hV]
  generalize hsdef : Real.sqrt τ = s at *
  have hspos : 0 < s := by simpa [← hsdef] using hs
  rw [← hsq]
  field_simp [ne_of_gt hD, ne_of_gt hG, ne_of_gt hspos]
  ring

end IndirectMultipliers.FiniteTimeGap
