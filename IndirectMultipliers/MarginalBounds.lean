import IndirectMultipliers.Optimization

/-! The coordinate-specific marginal-price bound derived from a bounded
dual box and nonnegative consumption derivatives. -/

namespace IndirectMultipliers.MarginalBounds

open scoped BigOperators

theorem aggregate_marginal_price_bound {m : ℕ}
    (lam derivative upper : Fin m → ℝ) (B : ℝ)
    (hlam : ∀ r, 0 ≤ lam r ∧ lam r ≤ B)
    (hderiv : ∀ r, 0 ≤ derivative r ∧ derivative r ≤ upper r) :
    0 ≤ (∑ r, lam r * derivative r) ∧
      (∑ r, lam r * derivative r) ≤ B * (∑ r, upper r) := by
  constructor
  · apply Finset.sum_nonneg
    intro r _
    exact mul_nonneg (hlam r).1 (hderiv r).1
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have h₀ : lam r * derivative r ≤ B * derivative r :=
      mul_le_mul_of_nonneg_right (hlam r).2 (hderiv r).1
    have hB : 0 ≤ B := (hlam r).1.trans (hlam r).2
    have h₁ : B * derivative r ≤ B * upper r :=
      mul_le_mul_of_nonneg_left (hderiv r).2 hB
    exact h₀.trans h₁

end IndirectMultipliers.MarginalBounds
