import IndirectMultipliers.Deterministic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The expectation step in the manuscript's two-price decision-loss result. -/

namespace IndirectMultipliers

open MeasureTheory

theorem two_price_randomized_regret
    {Ω : Type*} [MeasurableSpace Ω] (prob : Measure Ω)
    [IsProbabilityMeasure prob]
    (a q₀ q₁ curv : ℝ) (hcurv : 0 < curv) (X : Ω → ℝ)
    (h₀ : Integrable (fun ω =>
      curv * (X ω - (a - q₀) / curv) ^ 2 / 2) prob)
    (h₁ : Integrable (fun ω =>
      curv * (X ω - (a - q₁) / curv) ^ 2 / 2) prob) :
    (q₁ - q₀) ^ 2 / (8 * curv) ≤
      max (∫ ω, curv * (X ω - (a - q₀) / curv) ^ 2 / 2 ∂prob)
        (∫ ω, curv * (X ω - (a - q₁) / curv) ^ 2 / 2 ∂prob) := by
  let r₀ : Ω → ℝ := fun ω => curv * (X ω - (a - q₀) / curv) ^ 2 / 2
  let r₁ : Ω → ℝ := fun ω => curv * (X ω - (a - q₁) / curv) ^ 2 / 2
  have hsum : Integrable (fun ω => (r₀ ω + r₁ ω) / 2) prob :=
    (h₀.add h₁).div_const 2
  have hpoint : ∀ ω, (q₁ - q₀) ^ 2 / (8 * curv) ≤
      (r₀ ω + r₁ ω) / 2 := by
    intro ω
    exact two_price_average_regret a q₀ q₁ curv (X ω) hcurv
  have hint := integral_mono (integrable_const _ : Integrable
    (fun _ : Ω => (q₁ - q₀) ^ 2 / (8 * curv)) prob) hsum hpoint
  have hval : (q₁ - q₀) ^ 2 / (8 * curv) ≤
      ((∫ ω, r₀ ω ∂prob) + (∫ ω, r₁ ω ∂prob)) / 2 := by
    simp only [integral_const, measureReal_univ_eq_one, one_smul,
      integral_div] at hint
    rw [integral_add h₀ h₁] at hint
    exact hint
  have hmax₀ := le_max_left (∫ ω, r₀ ω ∂prob) (∫ ω, r₁ ω ∂prob)
  have hmax₁ := le_max_right (∫ ω, r₀ ω ∂prob) (∫ ω, r₁ ω ∂prob)
  change (q₁ - q₀) ^ 2 / (8 * curv) ≤
    max (∫ ω, r₀ ω ∂prob) (∫ ω, r₁ ω ∂prob)
  linarith

end IndirectMultipliers
