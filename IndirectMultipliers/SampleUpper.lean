import IndirectMultipliers.ClippedLog
import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! Fixed-confidence transfer for the clipped-log zero-frequency estimator.
The variance premise is the Bernoulli sample-mean fact used by Chebyshev;
an independent-sample construction is not yet included. -/

namespace IndirectMultipliers.SampleUpper

open MeasureTheory ProbabilityTheory
open IndirectMultipliers.ClippedLog

theorem clipped_log_confidence_from_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : MemLp V 2 μ)
    (Q q ε : ℝ) (hQ : 0 < Q) (hq : 0 ≤ q) (hqQ : q ≤ Q)
    (hε : 0 < ε)
    (hmean : μ[V] = Real.exp (-q / Q))
    (hvar : variance V μ /
      (ε / (Q * Real.exp 1)) ^ 2 ≤ 1 / 4) :
    μ.real {ω | ε <
      |-Q * Real.log (clip (Real.exp (-1)) (V ω)) - q|} ≤ 1 / 4 := by
  let c : ℝ := ε / (Q * Real.exp 1)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hsubset :
      {ω | ε < |-Q * Real.log (clip (Real.exp (-1)) (V ω)) - q|} ⊆
        {ω | c ≤ |V ω - μ[V]|} := by
    intro ω hω
    have hprice := clipped_price_error Q q (V ω) hQ hq hqQ
    rw [← hmean] at hprice
    have hprod : ε < Q * Real.exp 1 * |V ω - μ[V]| :=
      lt_of_lt_of_le hω hprice
    have hprod' : ε < |V ω - μ[V]| * (Q * Real.exp 1) := by
      nlinarith [hprod]
    have hcoef : 0 < Q * Real.exp 1 := mul_pos hQ (Real.exp_pos _)
    exact le_of_lt ((div_lt_iff₀ hcoef).mpr hprod')
  have hmeas := measureReal_mono (μ := μ) hsubset
  have hcheb := meas_ge_le_variance_div_sq hV hc
  have hvar_nonneg : 0 ≤ variance V μ := variance_nonneg V μ
  have hreal : μ.real {ω | c ≤ |V ω - μ[V]|} ≤
      variance V μ / c ^ 2 := by
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hcheb
    simpa [Measure.real, ENNReal.toReal_ofReal
      (div_nonneg hvar_nonneg (sq_nonneg c))] using h
  exact hmeas.trans (hreal.trans hvar)

end IndirectMultipliers.SampleUpper
