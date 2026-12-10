import IndirectMultipliers.ProbeProcess
import IndirectMultipliers.Calibration

/-! The log-survival calibration formula derived from actual sequential
conditional no-mark events, without resource independence. Here `noMark j`
uses `true` for no mark at resource stage `j`. -/

namespace IndirectMultipliers.CalibrationProcess

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess

theorem conditional_no_mark_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noMark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (noMark j))
    (m : ℕ) (β : ℝ) (w ε : ℕ → ℝ)
    (hcond : ∀ j < m, 0 < μ.real (prefixMarks noMark j) →
      conditionalMarkProbability μ noMark j =
        Real.exp (-β * w j + ε j)) :
    MeasurableSet (prefixMarks noMark m) ∧
      μ.real (prefixMarks noMark m) =
        ∏ j ∈ Finset.range m, Real.exp (-β * w j + ε j) := by
  let p : ℕ → ℝ := fun j =>
    if hj : j < m then Real.exp (-β * w j + ε j)
    else conditionalMarkProbability μ noMark j
  have hfull : ∀ j, 0 < μ.real (prefixMarks noMark j) →
      conditionalMarkProbability μ noMark j = p j := by
    intro j hpos
    by_cases hj : j < m
    · simp [p, hj, hcond j hj hpos]
    · simp [p, hj]
  have hsurv := prefix_probability_eq_survival μ noMark p hfull m
  have hprod : survival p m =
      ∏ j ∈ Finset.range m, Real.exp (-β * w j + ε j) := by
    unfold survival
    apply Finset.prod_congr rfl
    intro j hj
    simp [p, Finset.mem_range.mp hj]
  exact ⟨prefixMarks_measurable noMark hmark m, hsurv.trans hprod⟩

theorem conditional_no_mark_log_price {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noMark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (noMark j))
    (m : ℕ) (β : ℝ) (hβ : 0 < β) (w ε : ℕ → ℝ)
    (hcond : ∀ j < m, 0 < μ.real (prefixMarks noMark j) →
      conditionalMarkProbability μ noMark j =
        Real.exp (-β * w j + ε j)) :
    -Real.log (μ.real (prefixMarks noMark m)) / β =
      (∑ j ∈ Finset.range m, w j) -
        (∑ j ∈ Finset.range m, ε j) / β := by
  have hprob := (conditional_no_mark_probability μ noMark hmark m β w ε hcond).2
  rw [hprob, ← Real.exp_sum, Real.log_exp]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp
  ring

theorem conditional_no_mark_calibration_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noMark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (noMark j))
    (m : ℕ) (β : ℝ) (hβ : 0 < β) (w ε : ℕ → ℝ)
    (hcond : ∀ j < m, 0 < μ.real (prefixMarks noMark j) →
      conditionalMarkProbability μ noMark j =
        Real.exp (-β * w j + ε j)) :
    |(-Real.log (μ.real (prefixMarks noMark m)) / β) -
      (∑ j ∈ Finset.range m, w j)| ≤
        (∑ j ∈ Finset.range m, |ε j|) / β := by
  rw [conditional_no_mark_log_price μ noMark hmark m β hβ w ε hcond]
  have hsum := Finset.abs_sum_le_sum_abs (s := Finset.range m) (f := ε)
  have habs :
      |(∑ j ∈ Finset.range m, w j) -
          (∑ j ∈ Finset.range m, ε j) / β -
          (∑ j ∈ Finset.range m, w j)| =
        |∑ j ∈ Finset.range m, ε j| / β := by
    rw [show (∑ j ∈ Finset.range m, w j) -
        (∑ j ∈ Finset.range m, ε j) / β -
        (∑ j ∈ Finset.range m, w j) =
          -(∑ j ∈ Finset.range m, ε j) / β by ring]
    rw [abs_div, abs_neg, abs_of_pos hβ]
  rw [habs]
  exact div_le_div_of_nonneg_right hsum hβ.le

end IndirectMultipliers.CalibrationProcess
