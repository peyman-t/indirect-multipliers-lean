import IndirectMultipliers.ConditionalProbeMoments
import IndirectMultipliers.BinaryOracleBudget
import IndirectMultipliers.CappedSecondIdentity

/-! Stationary hazards after conditioning on the iteration history. -/

namespace IndirectMultipliers.ConditionalProbeStationary

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess
open IndirectMultipliers.ProbeProcessMoments
open IndirectMultipliers.ConditionalProbeMoments
open IndirectMultipliers.BinaryOracleBudget
open IndirectMultipliers.CappedSecondIdentity

theorem conditionalSurvival_const {Ω : Type*} (p₀ : Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    conditionalSurvival (fun _ => p₀) k ω = (p₀ ω)^k := by
  simp [conditionalSurvival]

/-- The shared-space conditional mean is exactly the scalar capped-decoder
mean from `DeadlineLimited`, with a history-dependent fixed hazard. -/
theorem conditional_capped_mean
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (p₀ : Ω → ℝ)
    (hrec : ∀ k,
      μ[survivalIndicator mark (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator mark k|m] ω * p₀ ω))
    (hp₀ : ∀ ω, 0 ≤ p₀ ω) (hp₁ : ∀ ω, p₀ ω < 1)
    (β : ℝ) (K : ℕ) :
    μ[processDecoder β mark K|m] =ᵐ[μ]
      (fun ω => cappedMean (p₀ ω) β K) := by
  have h := conditional_decoder_mean (m₀ := m₀) μ mark hmark m hm
    (fun _ => p₀) hrec β K
  exact h.mono (fun ω hω => by
    rw [hω]
    simp only [conditionalSurvival_const]
    rw [cappedMean, geometric_capped_scaled_mean (p₀ ω) β K
      (hp₀ ω) (hp₁ ω)])

/-- Exact finite conditional second moment under a stationary hazard. -/
theorem conditional_capped_second_finite
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (p₀ : Ω → ℝ)
    (hrec : ∀ k,
      μ[survivalIndicator mark (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator mark k|m] ω * p₀ ω))
    (β : ℝ) (K : ℕ) :
    μ[(fun ω => processDecoder β mark K ω ^ 2)|m] =ᵐ[μ]
      (fun ω => ∑ j ∈ Finset.range K,
        (p₀ ω)^(j + 1) *
          (harmonicReal (j + 1)^2 - harmonicReal j^2) / β^2) := by
  have h := conditional_decoder_second (m₀ := m₀) μ mark hmark m hm
    (fun _ => p₀) hrec β K
  exact h.mono (fun ω hω => by
    rw [hω]
    simp only [conditionalSurvival_const])

/-- The exact conditional second moment now agrees with the geometric capped
series used in the scalar variance theorem. -/
theorem conditional_capped_second
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (p₀ : Ω → ℝ)
    (hrec : ∀ k,
      μ[survivalIndicator mark (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator mark k|m] ω * p₀ ω))
    (hp₀ : ∀ ω, 0 ≤ p₀ ω) (hp₁ : ∀ ω, p₀ ω < 1)
    (β : ℝ) (hβ : 0 < β) (K : ℕ) :
    μ[(fun ω => processDecoder β mark K ω ^ 2)|m] =ᵐ[μ]
      (fun ω => cappedSecond (p₀ ω) β K) := by
  have h := conditional_capped_second_finite (m₀ := m₀)
    μ mark hmark m hm p₀ hrec β K
  exact h.mono (fun ω hω => by
    rw [hω]
    exact (capped_second_eq_finite_survival (p₀ ω) β K
      (hp₀ ω) (hp₁ ω) hβ).symm)

end IndirectMultipliers.ConditionalProbeStationary
