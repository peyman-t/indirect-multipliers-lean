import IndirectMultipliers.Optimization
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Ring

/-!
The paper's exact max-aggregation fiber bound on a common price box.
The number of resources is `n + 1`, so the corresponding minimax error is
`n * W / 2`.
-/

namespace IndirectMultipliers.MaxAggregation

open scoped BigOperators

noncomputable def maxMetric {n : ℕ} (w : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty w

def total {n : ℕ} (w : Fin (n + 1) → ℝ) : ℝ := ∑ i, w i

theorem coordinate_le_max {n : ℕ} (w : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    w i ≤ maxMetric w := by
  classical
  exact Finset.le_sup' w (Finset.mem_univ i)

theorem max_le_total {n : ℕ} (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) : maxMetric w ≤ total w := by
  classical
  apply Finset.sup'_le
  intro i _
  exact Finset.single_le_sum (s := Finset.univ)
    (by intro j _; exact hw j) (Finset.mem_univ i)

theorem total_le_card_mul_max {n : ℕ} (w : Fin (n + 1) → ℝ) :
    total w ≤ (n + 1 : ℝ) * maxMetric w := by
  classical
  have hsum : (∑ i : Fin (n + 1), w i) ≤
      ∑ _i : Fin (n + 1), maxMetric w := by
    exact Finset.sum_le_sum (by intro i _; exact coordinate_le_max w i)
  simpa [total, Finset.sum_const, mul_comm] using hsum

theorem max_le_bound {n : ℕ} (w : Fin (n + 1) → ℝ) (W : ℝ)
    (hw : ∀ i, w i ≤ W) : maxMetric w ≤ W := by
  classical
  exact Finset.sup'_le Finset.univ_nonempty w
    (by intro i _; exact hw i)

theorem max_fiber_diameter {n : ℕ} (w w' : Fin (n + 1) → ℝ)
    (W : ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W)
    (hw' : ∀ i, 0 ≤ w' i ∧ w' i ≤ W)
    (hmetric : maxMetric w = maxMetric w') :
    |total w - total w'| ≤ (n : ℝ) * W := by
  have hnon : 0 ≤ maxMetric w :=
    (hw 0).1.trans (coordinate_le_max w 0)
  have hW : maxMetric w ≤ W := max_le_bound w W (fun i => (hw i).2)
  have hbounds : maxMetric w ≤ total w ∧
      total w ≤ (n + 1 : ℝ) * maxMetric w :=
    ⟨max_le_total w (fun i => (hw i).1), total_le_card_mul_max w⟩
  have hbounds' : maxMetric w ≤ total w' ∧
      total w' ≤ (n + 1 : ℝ) * maxMetric w := by
    rw [hmetric]
    exact ⟨max_le_total w' (fun i => (hw' i).1), total_le_card_mul_max w'⟩
  have hfact : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hfact (sub_nonneg.mpr hW)]

/-- A decoder using the midpoint of every max fiber achieves the paper's
`(M-1)W/2` uniform error with `M = n+1`. -/
theorem max_midpoint_error {n : ℕ} (w : Fin (n + 1) → ℝ)
    (W : ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W) :
    |((n + 2 : ℝ) * maxMetric w / 2) - total w| ≤
      (n : ℝ) * W / 2 := by
  have hnon : 0 ≤ maxMetric w :=
    (hw 0).1.trans (coordinate_le_max w 0)
  have hW : maxMetric w ≤ W := max_le_bound w W (fun i => (hw i).2)
  have hlow := max_le_total w (fun i => (hw i).1)
  have hhi := total_le_card_mul_max w
  have hfact : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hfact (sub_nonneg.mpr hW)]

def maxLow (n : ℕ) (W : ℝ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then W else 0

def maxHigh (n : ℕ) (W : ℝ) : Fin (n + 1) → ℝ := fun _ => W

theorem maxLow_metric {n : ℕ} (W : ℝ) (hW : 0 ≤ W) :
    maxMetric (maxLow n W) = W := by
  apply le_antisymm
  · exact max_le_bound _ W (by
      intro i
      by_cases hi : i = 0 <;> simp [maxLow, hi, hW])
  · simpa [maxLow] using coordinate_le_max (maxLow n W) 0

theorem maxHigh_metric {n : ℕ} (W : ℝ) :
    maxMetric (maxHigh n W) = W := by
  apply le_antisymm
  · exact max_le_bound _ W (by intro i; rfl)
  · simpa [maxHigh] using coordinate_le_max (maxHigh n W) 0

theorem maxLow_total {n : ℕ} (W : ℝ) : total (maxLow n W) = W := by
  classical
  simp [total, maxLow, Finset.sum_ite_eq']

theorem maxHigh_total {n : ℕ} (W : ℝ) :
    total (maxHigh n W) = (n + 1 : ℝ) * W := by
  simp [total, maxHigh, Finset.sum_const, mul_comm]

/-- Extremal states in one maximum-metric fiber force the converse
`(M-1)W/2` for every deterministic decoder. -/
theorem max_decoder_lower {n : ℕ} (W : ℝ) (hW : 0 ≤ W) (f : ℝ → ℝ) :
    (n : ℝ) * W / 2 ≤
      max |f (maxMetric (maxLow n W)) - total (maxLow n W)|
        |f (maxMetric (maxHigh n W)) - total (maxHigh n W)| := by
  rw [maxLow_metric W hW, maxHigh_metric W,
    maxLow_total, maxHigh_total]
  have h₀ := le_max_left |f W - W| |f W - (n + 1 : ℝ) * W|
  have h₁ := le_max_right |f W - W| |f W - (n + 1 : ℝ) * W|
  have ha := abs_le.mp h₀
  have hb := abs_le.mp h₁
  nlinarith

end IndirectMultipliers.MaxAggregation
