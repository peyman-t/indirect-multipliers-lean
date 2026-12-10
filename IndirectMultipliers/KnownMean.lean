import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Basic

/-! A known resource count makes the arithmetic mean an exact scalar-sum
representation, as used in the paper's deterministic baseline. -/

namespace IndirectMultipliers.KnownMean

open scoped BigOperators

noncomputable def arithmeticMean {M : ℕ} (w : Fin M → ℝ) : ℝ :=
  (∑ r : Fin M, w r) / M

theorem recover_total {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ) :
    (M : ℝ) * arithmeticMean w = ∑ r : Fin M, w r := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  unfold arithmeticMean
  field_simp

end IndirectMultipliers.KnownMean
