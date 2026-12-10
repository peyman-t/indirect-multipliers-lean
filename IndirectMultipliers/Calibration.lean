import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Conditional zero-event probabilities and log-survival calibration. -/

namespace IndirectMultipliers.Calibration

theorem conditional_survival_price {m : ℕ} (β : ℝ) (hβ : 0 < β)
    (w ε : Fin m → ℝ) :
    -Real.log (∏ i : Fin m, Real.exp (-β * w i + ε i)) / β =
      (∑ i : Fin m, w i) - (∑ i : Fin m, ε i) / β := by
  rw [← Real.exp_sum, Real.log_exp]
  have hsum :
      (∑ i : Fin m, (-β * w i + ε i)) =
        -β * (∑ i : Fin m, w i) + (∑ i : Fin m, ε i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  field_simp
  ring

theorem calibration_error_bound {m : ℕ} (β : ℝ) (hβ : 0 < β)
    (w ε : Fin m → ℝ) :
    |(-Real.log (∏ i : Fin m, Real.exp (-β * w i + ε i)) / β) -
        (∑ i : Fin m, w i)| ≤
      (∑ i : Fin m, |ε i|) / β := by
  rw [conditional_survival_price β hβ w ε]
  have hsum := Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := ε)
  have habs :
      |(∑ i : Fin m, w i) - (∑ i : Fin m, ε i) / β -
          (∑ i : Fin m, w i)| = |∑ i : Fin m, ε i| / β := by
    rw [show (∑ i : Fin m, w i) - (∑ i : Fin m, ε i) / β -
        (∑ i : Fin m, w i) = -(∑ i : Fin m, ε i) / β by ring]
    rw [abs_div, abs_neg, abs_of_pos hβ]
  rw [habs]
  exact div_le_div_of_nonneg_right hsum hβ.le

end IndirectMultipliers.Calibration
