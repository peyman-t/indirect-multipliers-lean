import IndirectMultipliers.Deterministic
import Mathlib.Tactic.NormNum

/-! Exact arithmetic checks of the paper's illustrative ambiguity and regret examples. -/

namespace IndirectMultipliers.IllustrativeExamples

def costMaximum (w : Fin 3 → ℝ) : ℝ := max (w 0) (max (w 1) (w 2))
def costTotal (w : Fin 3 → ℝ) : ℝ := w 0 + w 1 + w 2

def low : Fin 3 → ℝ := fun i => if i.val = 0 then 8 else 1
def high : Fin 3 → ℝ := fun _ => 8

theorem equal_maximum : costMaximum low = costMaximum high := by
  norm_num [costMaximum, low, high]

theorem different_totals : costTotal low = 10 ∧ costTotal high = 24 := by
  norm_num [costTotal, low, high]

theorem maximum_decoder_pair_error (f : ℝ → ℝ) :
    7 ≤ max |f (costMaximum low) - costTotal low|
      |f (costMaximum high) - costTotal high| := by
  rw [equal_maximum]
  rcases different_totals with ⟨hlo, hhi⟩
  rw [hlo, hhi]
  have h₀ := le_max_left |f (costMaximum high) - 10|
    |f (costMaximum high) - 24|
  have h₁ := le_max_right |f (costMaximum high) - 10|
    |f (costMaximum high) - 24|
  have ha := abs_le.mp h₀
  have hb := abs_le.mp h₁
  linarith

theorem quadratic_example_optimizers :
    (30 - 10 : ℝ) / 1 = 20 ∧
      (30 - 24 : ℝ) / 1 = 6 ∧
      ((30 - 10 : ℝ) / 1 + (30 - 24 : ℝ) / 1) / 2 = 13 := by
  norm_num

theorem quadratic_example_minimax_regret :
    (24 - 10 : ℝ) ^ 2 / (8 * 1) = 24.5 ∧
      (1 * (13 - 20 : ℝ) ^ 2 / 2) = 24.5 ∧
      (1 * (13 - 6 : ℝ) ^ 2 / 2) = 24.5 := by
  norm_num

end IndirectMultipliers.IllustrativeExamples
