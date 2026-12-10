import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The derivative and scalar best response used in the paper's concrete
log-utility allocation example. -/

namespace IndirectMultipliers.LogBestResponse

theorem log_utility_hasDerivAt (ω x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun y : ℝ => ω * Real.log (1 + y)) (ω / (1 + x)) x := by
  have hx0 : 1 + x ≠ 0 := by linarith
  have hinner : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x) using 1; ring
  have h := ((Real.hasDerivAt_log hx0).comp x hinner).const_mul ω
  convert h using 1; ring

theorem log_tangent (x u : ℝ) (hx : -1 < x) (hu : -1 < u) :
    Real.log (1 + u) ≤ Real.log (1 + x) + (u - x) / (1 + x) := by
  have hx0 : 0 < 1 + x := by linarith
  have hu0 : 0 < 1 + u := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hu0 hx0)
  rw [Real.log_div (ne_of_gt hu0) (ne_of_gt hx0)] at h
  have hfrac : (1 + u) / (1 + x) - 1 = (u - x) / (1 + x) := by
    field_simp
  rw [hfrac] at h
  linarith

def clip04 (x : ℝ) : ℝ := max 0 (min 4 x)

theorem clip04_mem (x : ℝ) : 0 ≤ clip04 x ∧ clip04 x ≤ 4 := by
  unfold clip04
  constructor
  · exact le_max_left 0 _
  · exact max_le (by norm_num) (min_le_left 4 x)

/-- The clipped stationary point obeys the first-order maximization
condition for `ω log (1+x) - qx` on `[0,4]`. -/
theorem clip04_first_order (ω q u : ℝ)
    (hω : 0 < ω) (hq : 0 < q) (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    (ω / (1 + clip04 (ω / q - 1)) - q) *
      (u - clip04 (ω / q - 1)) ≤ 0 := by
  let y := ω / q - 1
  by_cases hy0 : y ≤ 0
  · have hclip : clip04 y = 0 := by
      have hy4 : y ≤ 4 := le_trans hy0 (by norm_num)
      simp only [clip04, min_eq_right hy4, max_eq_left hy0]
    have hωq : ω ≤ q := by
      dsimp [y] at hy0
      have h := (div_le_iff₀ hq).mp (by linarith : ω / q ≤ 1)
      linarith
    rw [show ω / q - 1 = y by rfl, hclip]
    norm_num
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0
  · by_cases hy4 : 4 ≤ y
    · have hclip : clip04 y = 4 := by
        simp [clip04, min_eq_left hy4]
      have hωq : 5 * q ≤ ω := by
        dsimp [y] at hy4
        have h := (le_div_iff₀ hq).mp (by linarith : 5 ≤ ω / q)
        nlinarith
      rw [show ω / q - 1 = y by rfl, hclip]
      norm_num
      exact mul_nonpos_of_nonneg_of_nonpos (by
        apply sub_nonneg.mpr
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).2
        nlinarith) (by linarith)
    · have hypos : 0 < y := lt_of_not_ge hy0
      have hylt : y < 4 := lt_of_not_ge hy4
      have hclip : clip04 y = y := by
        simp [clip04, min_eq_right hylt.le, max_eq_right hypos.le]
      rw [show ω / q - 1 = y by rfl, hclip]
      have hden : 1 + y = ω / q := by dsimp [y]; ring
      rw [hden]
      have hω0 : ω ≠ 0 := ne_of_gt hω
      have hq0 : q ≠ 0 := ne_of_gt hq
      field_simp

theorem log_best_response (ω q u : ℝ)
    (hω : 0 < ω) (hq : 0 < q) (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    ω * Real.log (1 + u) - q * u ≤
      ω * Real.log (1 + clip04 (ω / q - 1)) -
        q * clip04 (ω / q - 1) := by
  let x := clip04 (ω / q - 1)
  have hx0 : 0 ≤ x := (clip04_mem _).1
  have ht := log_tangent x u (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left ht hω.le
  have hfirst := clip04_first_order ω q u hω hq hu0 hu4
  have hden : 1 + x ≠ 0 := by linarith
  have hdecomp :
      ω * (Real.log (1 + x) + (u - x) / (1 + x)) - q * u =
        ω * Real.log (1 + x) - q * x +
          (ω / (1 + x) - q) * (u - x) := by
    field_simp
    ring
  change ω * Real.log (1 + u) - q * u ≤
    ω * Real.log (1 + x) - q * x
  calc
    ω * Real.log (1 + u) - q * u ≤
        ω * (Real.log (1 + x) + (u - x) / (1 + x)) - q * u := by linarith
    _ = ω * Real.log (1 + x) - q * x +
        (ω / (1 + x) - q) * (u - x) := hdecomp
    _ ≤ ω * Real.log (1 + x) - q * x := by linarith

theorem zero_price_best_response (ω u : ℝ)
    (hω : 0 < ω) (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    ω * Real.log (1 + u) ≤ ω * Real.log 5 := by
  have hu : 0 < 1 + u := by linarith
  have hlog := Real.log_le_log hu (by linarith : 1 + u ≤ (5 : ℝ))
  exact mul_le_mul_of_nonneg_left (by simpa using hlog) hω.le

end IndirectMultipliers.LogBestResponse
