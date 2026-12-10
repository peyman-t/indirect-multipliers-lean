import IndirectMultipliers.Optimization

/-! The finite-resource stale-observation discrepancy bound used in the drift
discussion. -/

namespace IndirectMultipliers.DelayBound

open scoped BigOperators

theorem stale_price_discrepancy {m : ℕ}
    (current stale L τ : Fin m → ℝ)
    (hlocal : ∀ r, |stale r - current r| ≤ L r * τ r) :
    |(∑ r, stale r) - (∑ r, current r)| ≤
      ∑ r, L r * τ r := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ r : Fin m, (stale r - current r)| ≤
        ∑ r : Fin m, |stale r - current r| :=
      Finset.abs_sum_le_sum_abs (s := Finset.univ)
        (f := fun r => stale r - current r)
    _ ≤ ∑ r : Fin m, L r * τ r :=
      Finset.sum_le_sum (by intro r _; exact hlocal r)

end IndirectMultipliers.DelayBound
