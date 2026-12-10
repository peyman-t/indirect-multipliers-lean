import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! A uniform conditional first-moment bound also bounds the unconditional mean. -/

namespace IndirectMultipliers.ConditionalMoment

open MeasureTheory

theorem integral_le_of_conditional_expectation_le
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)]
    (X : Ω → ℝ) (hX : Integrable X μ)
    (C : ℝ)
    (hcond : ∀ᵐ ω ∂μ, μ[X|m] ω ≤ C) :
    (∫ ω, X ω ∂μ) ≤ C := by
  have hmono := integral_mono_ae
    (integrable_condExp (μ := μ) (m := m) (f := X))
    (integrable_const C) hcond
  have heq : (∫ ω, μ[X|m] ω ∂μ) = (∫ ω, X ω ∂μ) := by
    simpa only [setIntegral_univ] using
      (setIntegral_condExp (μ := μ) (m := m) (f := X) hm hX
        MeasurableSet.univ)
  rw [heq] at hmono
  simpa using hmono

end IndirectMultipliers.ConditionalMoment
