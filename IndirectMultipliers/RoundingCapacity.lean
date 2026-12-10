import IndirectMultipliers.StochasticRounding
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! The manuscript's explicit step-size choice makes the sum of local
stochastic-rounding ceilings fit in the `0,...,L` aggregate field. -/

namespace IndirectMultipliers.RoundingCapacity

open scoped BigOperators

theorem sum_ceil_div_le (M L : ℕ) (W : Fin M → ℝ)
    (hW : ∀ r, 0 ≤ W r) (hLM : M < L)
    (Q : ℝ) (hQ : 0 < Q) (hQsum : Q = ∑ r : Fin M, W r) :
    let d := Q / ((L : ℝ) - M)
    (∑ r : Fin M, Nat.ceil (W r / d)) ≤ L := by
  let d : ℝ := Q / ((L : ℝ) - M)
  have hden : 0 < (L : ℝ) - M := by
    have hLMreal : (M : ℝ) < L := by exact_mod_cast hLM
    linarith
  have hd : 0 < d := div_pos hQ hden
  have hterms (r : Fin M) :
      ((Nat.ceil (W r / d) : ℕ) : ℝ) ≤ W r / d + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (hW r) hd.le)).le
  have hsum :
      (∑ r : Fin M, ((Nat.ceil (W r / d) : ℕ) : ℝ)) ≤
        ∑ r : Fin M, (W r / d + 1) :=
    Finset.sum_le_sum (by intro r _; exact hterms r)
  have hreal : (∑ r : Fin M, (W r / d + 1)) = (L : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [← hQsum]
    have hden0 : (L : ℝ) - M ≠ 0 := ne_of_gt hden
    have hd0 : d ≠ 0 := ne_of_gt hd
    dsimp [d]
    field_simp
  have hcast : ((∑ r : Fin M, Nat.ceil (W r / d) : ℕ) : ℝ) ≤ (L : ℝ) := by
    simpa only [Nat.cast_sum] using hsum.trans_eq hreal
  change (∑ r : Fin M, Nat.ceil (W r / d)) ≤ L
  exact_mod_cast hcast

/-- If every nonnegative local bound sums to zero, any positive step needs no
field level at all. -/
theorem sum_ceil_div_zero {M : ℕ} (W : Fin M → ℝ)
    (hW : ∀ r, 0 ≤ W r) (hsum : (∑ r : Fin M, W r) = 0)
    (d : ℝ) :
    (∑ r : Fin M, Nat.ceil (W r / d)) = 0 := by
  have hzero (r : Fin M) : W r = 0 := by
    have hle : W r ≤ ∑ i : Fin M, W i :=
      Finset.single_le_sum (fun i _ => hW i) (Finset.mem_univ r)
    linarith [hW r]
  simp [hzero]

end IndirectMultipliers.RoundingCapacity
