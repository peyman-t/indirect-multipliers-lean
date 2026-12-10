import IndirectMultipliers.MaxAggregation

/-! Exact minimum-aggregation fiber bound, obtained by complementing the box. -/

namespace IndirectMultipliers.MinAggregation

open scoped BigOperators
open IndirectMultipliers.MaxAggregation

noncomputable def minMetric {n : ℕ} (w : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty w

def complement {n : ℕ} (W : ℝ) (w : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ := fun i => W - w i

theorem complement_involutive {n : ℕ} (W : ℝ) (w : Fin (n + 1) → ℝ) :
    complement W (complement W w) = w := by
  funext i
  simp [complement]

theorem complement_box {n : ℕ} (W : ℝ) (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W) :
    ∀ i, 0 ≤ complement W w i ∧ complement W w i ≤ W := by
  intro i
  dsimp [complement]
  constructor <;> linarith [(hw i).1, (hw i).2]

theorem total_complement {n : ℕ} (W : ℝ) (w : Fin (n + 1) → ℝ) :
    total (complement W w) = (n + 1 : ℝ) * W - total w := by
  simp [total, complement, Finset.sum_sub_distrib, Finset.sum_const, mul_comm]

theorem min_eq_sub_max_complement {n : ℕ}
    (W : ℝ) (w : Fin (n + 1) → ℝ) :
    minMetric w = W - maxMetric (complement W w) := by
  classical
  apply le_antisymm
  · have h : maxMetric (complement W w) ≤ W - minMetric w := by
      apply max_le_bound
      intro i
      have hmin := Finset.inf'_le w (Finset.mem_univ i)
      change minMetric w ≤ w i at hmin
      dsimp [complement]
      linarith
    linarith
  · apply Finset.le_inf' Finset.univ_nonempty w
    intro i _
    have hmax := coordinate_le_max (complement W w) i
    dsimp [complement] at hmax
    linarith

theorem max_complement_eq_sub_min {n : ℕ}
    (W : ℝ) (w : Fin (n + 1) → ℝ) :
    maxMetric (complement W w) = W - minMetric w := by
  linarith [min_eq_sub_max_complement W w]

theorem min_fiber_diameter {n : ℕ} (w w' : Fin (n + 1) → ℝ)
    (W : ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W)
    (hw' : ∀ i, 0 ≤ w' i ∧ w' i ≤ W)
    (hmetric : minMetric w = minMetric w') :
    |total w - total w'| ≤ (n : ℝ) * W := by
  have hmax : maxMetric (complement W w) =
      maxMetric (complement W w') := by
    rw [max_complement_eq_sub_min, max_complement_eq_sub_min, hmetric]
  have h := max_fiber_diameter (complement W w) (complement W w')
    W (complement_box W w hw) (complement_box W w' hw') hmax
  rw [total_complement, total_complement] at h
  have hdiff :
      |((n + 1 : ℝ) * W - total w) -
          ((n + 1 : ℝ) * W - total w')| =
        |total w - total w'| := by
    rw [show ((n + 1 : ℝ) * W - total w) -
        ((n + 1 : ℝ) * W - total w') =
          -(total w - total w') by ring, abs_neg]
  rw [hdiff] at h
  exact h

theorem min_midpoint_error {n : ℕ} (w : Fin (n + 1) → ℝ)
    (W : ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ W) :
    |(((n + 2 : ℝ) * minMetric w + (n : ℝ) * W) / 2) - total w| ≤
      (n : ℝ) * W / 2 := by
  have h := max_midpoint_error (complement W w) W
    (complement_box W w hw)
  rw [max_complement_eq_sub_min, total_complement] at h
  have harg :
      (((n + 2 : ℝ) * minMetric w + (n : ℝ) * W) / 2) - total w =
        -((n + 2 : ℝ) * (W - minMetric w) / 2 -
          ((n + 1 : ℝ) * W - total w)) := by ring
  rw [harg, abs_neg]
  exact h

def minLow (n : ℕ) (W : ℝ) : Fin (n + 1) → ℝ :=
  complement W (maxHigh n W)

def minHigh (n : ℕ) (W : ℝ) : Fin (n + 1) → ℝ :=
  complement W (maxLow n W)

theorem minLow_metric {n : ℕ} (W : ℝ) :
    minMetric (minLow n W) = 0 := by
  rw [min_eq_sub_max_complement W (minLow n W)]
  simp [minLow, complement_involutive, maxHigh_metric]

theorem minHigh_metric {n : ℕ} (W : ℝ) (hW : 0 ≤ W) :
    minMetric (minHigh n W) = 0 := by
  rw [min_eq_sub_max_complement W (minHigh n W)]
  simp [minHigh, complement_involutive, maxLow_metric W hW]

theorem minLow_total {n : ℕ} (W : ℝ) : total (minLow n W) = 0 := by
  rw [minLow, total_complement, maxHigh_total]
  ring

theorem minHigh_total {n : ℕ} (W : ℝ) :
    total (minHigh n W) = (n : ℝ) * W := by
  rw [minHigh, total_complement, maxLow_total]
  ring

theorem min_decoder_lower {n : ℕ} (W : ℝ) (hW : 0 ≤ W) (f : ℝ → ℝ) :
    (n : ℝ) * W / 2 ≤
      max |f (minMetric (minLow n W)) - total (minLow n W)|
        |f (minMetric (minHigh n W)) - total (minHigh n W)| := by
  rw [minLow_metric, minHigh_metric W hW, minLow_total, minHigh_total]
  have h₀ := le_max_left |f 0 - 0| |f 0 - (n : ℝ) * W|
  have h₁ := le_max_right |f 0 - 0| |f 0 - (n : ℝ) * W|
  have ha := abs_le.mp h₀
  have hb := abs_le.mp h₁
  nlinarith

end IndirectMultipliers.MinAggregation
