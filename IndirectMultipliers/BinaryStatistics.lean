import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace IndirectMultipliers.BinaryStatistics

/-- The omitted harmonic tail in the capped inverse-binomial decoder is
bounded by the geometric tail. This is the deterministic series step in
Eq. (truncbias), with `p` the mark probability and `β` the fixed scale. -/
theorem harmonic_tail_bound (K : ℕ) (p β : ℝ)
    (hp : 0 ≤ p) (hp1 : p < 1) (hβ : 0 < β) :
    (∑' n : ℕ, p ^ (K + 1 + n) / (β * (K + 1 + n))) ≤
      p ^ (K + 1) / (β * (K + 1) * (1 - p)) := by
  have hterm : ∀ n : ℕ,
      p ^ (K + 1 + n) / (β * (K + 1 + n)) ≤
        p ^ (K + 1 + n) / (β * (K + 1)) := by
    intro n
    have hden : β * (↑K + 1) ≤ β * (↑K + 1 + ↑n) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hβ)
      exact le_add_of_nonneg_right (Nat.cast_nonneg n)
    exact div_le_div_of_nonneg_left (pow_nonneg hp _) (by positivity) hden
  have hgeom : Summable (fun n : ℕ =>
      p ^ (K + 1 + n) / (β * (K + 1))) := by
    have h := (summable_geometric_of_lt_one hp hp1).mul_left
      (p ^ (K + 1) / (β * (K + 1)))
    convert h using 1 with n
    rw [pow_add]
    ring
  have htail : Summable (fun n : ℕ =>
      p ^ (K + 1 + n) / (β * (K + 1 + n))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hterm hgeom
  calc
    (∑' n : ℕ, p ^ (K + 1 + n) / (β * (K + 1 + n))) ≤
        ∑' n : ℕ, p ^ (K + 1 + n) / (β * (K + 1)) :=
      htail.tsum_le_tsum hterm hgeom
    _ = p ^ (K + 1) / (β * (K + 1) * (1 - p)) := by
      calc
        (∑' n : ℕ, p ^ (K + 1 + n) / (β * (K + 1))) =
            (p ^ (K + 1) / (β * (K + 1))) * (∑' n : ℕ, p ^ n) := by
          rw [← tsum_mul_left]
          congr 1
          funext n
          rw [pow_add]
          ring
        _ = p ^ (K + 1) / (β * (K + 1) * (1 - p)) := by
          rw [tsum_geometric_of_lt_one hp hp1]
          have hK : (↑K + 1 : ℝ) ≠ 0 := by positivity
          have hpne : 1 - p ≠ 0 := by linarith
          field_simp

/-- Rational simplification of the Bernoulli Fisher information after setting
`E = exp (βq)`. The exponential derivative and positivity are separate steps. -/
theorem fisher_information_rational_identity (β E : ℝ) (hE : 1 < E) :
    (β / E) ^ 2 / ((1 - 1 / E) * (1 / E)) = β ^ 2 / (E - 1) := by
  have hE0 : E ≠ 0 := by linarith
  have hE1 : E - 1 ≠ 0 := by linarith
  field_simp
  ring

end IndirectMultipliers.BinaryStatistics
