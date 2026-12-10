import IndirectMultipliers.ConditionalCenteredVariance

/-! Exact centered conditional variance of the stationary sequential decoder
under an iteration-history sigma field. -/

namespace IndirectMultipliers.ConditionalProbeVariance

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess
open IndirectMultipliers.ProbeProcessMoments
open IndirectMultipliers.BinaryOracleBudget
open IndirectMultipliers.ConditionalProbeStationary
open IndirectMultipliers.ConditionalCenteredVariance

theorem conditional_stationary_decoder_variance
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)]
    (p₀ q₀ : Ω → ℝ)
    (hrec : ∀ k,
      μ[survivalIndicator mark (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator mark k|m] ω * p₀ ω))
    (hp₀ : ∀ ω, 0 ≤ p₀ ω) (hp₁ : ∀ ω, p₀ ω < 1)
    (β Q : ℝ) (K : ℕ) (hK : 1 ≤ K) (hβ : 0 < β)
    (hq₀ : ∀ ω, 0 ≤ q₀ ω) (hqQ : ∀ ω, q₀ ω ≤ Q)
    (hp : ∀ ω, p₀ ω = 1 - Real.exp (-β * q₀ ω))
    (hYint : Integrable (processDecoder β mark K) μ)
    (hY2int : Integrable
      (fun ω => processDecoder β mark K ω ^ 2) μ)
    (haint : Integrable (fun ω => cappedMean (p₀ ω) β K) μ)
    (ha2int : Integrable (fun ω => (cappedMean (p₀ ω) β K)^2) μ)
    (hcrossint : Integrable (fun ω =>
      cappedMean (p₀ ω) β K * processDecoder β mark K ω) μ)
    (ha : StronglyMeasurable[m]
      (fun ω => cappedMean (p₀ ω) β K)) :
    μ[(fun ω => processDecoder β mark K ω -
      cappedMean (p₀ ω) β K)|m] =ᵐ[μ] (0 : Ω → ℝ) ∧
    (∀ᵐ ω ∂μ,
      μ[(fun ω => (processDecoder β mark K ω -
        cappedMean (p₀ ω) β K)^2)|m] ω ≤
          Real.pi^2 / (6 * β^2)) := by
  let Y : Ω → ℝ := processDecoder β mark K
  let a : Ω → ℝ := fun ω => cappedMean (p₀ ω) β K
  let s : Ω → ℝ := fun ω => cappedSecond (p₀ ω) β K
  have hmean : μ[Y|m] =ᵐ[μ] a :=
    conditional_capped_mean (m₀ := m₀) μ mark hmark m hm p₀
      hrec hp₀ hp₁ β K
  have hsecond : μ[(fun ω => Y ω ^ 2)|m] =ᵐ[μ] s :=
    conditional_capped_second (m₀ := m₀) μ mark hmark m hm p₀
      hrec hp₀ hp₁ β hβ K
  have hzero := conditional_centered_mean_zero (m₀ := m₀)
    μ Y a hYint haint m hm ha hmean
  have hcenter := conditional_centered_second (m₀ := m₀)
    μ Y a s hYint hY2int ha2int hcrossint m hm ha hmean hsecond
  refine ⟨hzero, hcenter.mono (fun ω h => ?_)⟩
  rw [h]
  exact capped_centered_second_le (p₀ ω) β (q₀ ω) Q K
    hK hβ (hq₀ ω) (hqQ ω) (hp ω)

end IndirectMultipliers.ConditionalProbeVariance
