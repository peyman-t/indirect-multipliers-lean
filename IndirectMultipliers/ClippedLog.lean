import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Deterministic stability of the clipped-log estimator in `cor:sample`. -/

namespace IndirectMultipliers.ClippedLog

theorem log_lipschitz_above {a x y : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hay : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hy : 0 < y := lt_of_lt_of_le ha hay
  by_cases hxy : x ≤ y
  · have hlog : Real.log y - Real.log x ≤ (y - x) / x := by
      have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
      rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at h
      convert h using 1; field_simp
    have hdiv : (y - x) / x ≤ (y - x) / a :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) ha hax
    have hlogorder : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hlogorder),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    calc
      -(Real.log x - Real.log y) = Real.log y - Real.log x := by ring
      _ ≤ (y - x) / x := hlog
      _ ≤ (y - x) / a := hdiv
      _ = -(x - y) / a := by ring
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hlog : Real.log x - Real.log y ≤ (x - y) / y := by
      have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
      rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at h
      convert h using 1; field_simp
    have hdiv : (x - y) / y ≤ (x - y) / a :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) ha hay
    rw [abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx))]
    exact hlog.trans hdiv

def clip (a x : ℝ) : ℝ := max a (min 1 x)

theorem clip_lower (a x : ℝ) : a ≤ clip a x := le_max_left _ _

theorem clip_fixed {a x : ℝ} (hax : a ≤ x) (hx1 : x ≤ 1) :
    clip a x = x := by
  simp [clip, min_eq_right hx1, max_eq_right hax]

theorem clip_lipschitz (a x y : ℝ) :
    |clip a x - clip a y| ≤ |x - y| := by
  have hmin := abs_min_sub_min_le_max (1 : ℝ) x 1 y
  have hmax := abs_max_sub_max_le_max a (min 1 x) a (min 1 y)
  have hmin' : |min 1 x - min 1 y| ≤ |x - y| := by
    simpa using hmin
  have hmax' : |clip a x - clip a y| ≤ |min 1 x - min 1 y| := by
    simpa [clip] using hmax
  exact hmax'.trans hmin'

theorem clipped_log_stability {a v x : ℝ}
    (ha : 0 < a) (hav : a ≤ v) (hv1 : v ≤ 1) :
    |Real.log (clip a x) - Real.log v| ≤ |x - v| / a := by
  have hlog := log_lipschitz_above ha (clip_lower a x) (clip_lower a v)
  rw [clip_fixed hav hv1] at hlog
  have hclip : |clip a x - v| ≤ |x - v| := by
    simpa [clip_fixed hav hv1] using clip_lipschitz a x v
  exact hlog.trans
    (div_le_div_of_nonneg_right hclip ha.le)

/-- The clipped empirical zero-frequency decoder has error at most `Qe`
times the frequency error on the manuscript's price interval. -/
theorem clipped_price_error (Q q x : ℝ)
    (hQ : 0 < Q) (hq : 0 ≤ q) (hqQ : q ≤ Q) :
    |-Q * Real.log (clip (Real.exp (-1)) x) - q| ≤
      Q * Real.exp 1 * |x - Real.exp (-q / Q)| := by
  let a := Real.exp (-1)
  let v := Real.exp (-q / Q)
  have hdiv₀ : 0 ≤ q / Q := div_nonneg hq hQ.le
  have hdiv₁ : q / Q ≤ 1 := by
    apply (div_le_iff₀ hQ).mpr
    simpa using hqQ
  have hav : a ≤ v := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hv1 : v ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show -q / Q ≤ (0 : ℝ) by
      rw [neg_div]
      linarith)
    simpa [v] using h
  have ha : 0 < a := Real.exp_pos _
  have hlog := clipped_log_stability ha hav hv1 (x := x)
  have hqeq : -Q * Real.log v = q := by
    dsimp [v]
    rw [Real.log_exp]
    field_simp
  calc
    |-Q * Real.log (clip a x) - q| =
        |-Q * (Real.log (clip a x) - Real.log v)| := by rw [← hqeq]; ring
    _ = Q * |Real.log (clip a x) - Real.log v| := by
      rw [abs_mul, abs_neg, abs_of_pos hQ]
    _ ≤ Q * (|x - v| / a) := mul_le_mul_of_nonneg_left hlog hQ.le
    _ = Q * Real.exp 1 * |x - v| := by
      dsimp [a]
      rw [Real.exp_neg]
      field_simp [ne_of_gt (Real.exp_pos (1 : ℝ))]
      ring

end IndirectMultipliers.ClippedLog
