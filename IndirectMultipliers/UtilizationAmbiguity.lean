import IndirectMultipliers.LogBestResponse
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The paper's utilization-only counterexample: every positive utility
weight fills the unit capacity, while its stationarity price changes. -/

namespace IndirectMultipliers.UtilizationAmbiguity

open IndirectMultipliers.LogBestResponse

noncomputable def utility (a x : ℝ) : ℝ := a * Real.log (1 + x)

theorem unit_capacity_optimal (a x : ℝ) (ha : 0 < a)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    utility a x ≤ utility a 1 := by
  have hpos : 0 < 1 + x := by linarith
  have hlog := Real.log_le_log hpos (by linarith : 1 + x ≤ (2 : ℝ))
  simpa [utility, one_add_one_eq_two] using
    (mul_le_mul_of_nonneg_left hlog ha.le)

theorem unit_capacity_stationarity (a : ℝ) :
    HasDerivAt (utility a) (a / 2) 1 := by
  simpa [utility, one_add_one_eq_two] using
    (log_utility_hasDerivAt a 1 (by norm_num))

theorem same_utilization_different_prices :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → utility 1 x ≤ utility 1 1) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → utility 2 x ≤ utility 2 1) ∧
      (1 : ℝ) / 2 ≠ (2 : ℝ) / 2 := by
  refine ⟨fun x hx0 hx1 => unit_capacity_optimal 1 x (by norm_num) hx0 hx1,
    fun x hx0 hx1 => unit_capacity_optimal 2 x (by norm_num) hx0 hx1, by norm_num⟩

end IndirectMultipliers.UtilizationAmbiguity
