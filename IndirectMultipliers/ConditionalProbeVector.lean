import IndirectMultipliers.ConditionalProbeVariance
import IndirectMultipliers.BinaryOracleBudget
import IndirectMultipliers.BinaryOracleConditional

/-! Coordinatewise stationary probe laws yield the full martingale-noise
premises of the closed convergence theorem without coordinate independence. -/

namespace IndirectMultipliers.ConditionalProbeVector

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.ProbeProcessMoments
open IndirectMultipliers.BinaryOracleBudget
open IndirectMultipliers.ConditionalProbeVariance
open IndirectMultipliers.ConditionalProbeStationary
open IndirectMultipliers.BinaryOracleConditional

/-- Actual stationary conditional probe laws provide the coordinate raw
second-moment premise for the full oracle budget. -/
theorem conditional_vector_decoder_raw_second
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ}
    (mark : Fin d → ℕ → Ω → Bool)
    (hmark : ∀ i j, Measurable (mark i j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (p₀ q₀ : Fin d → Ω → ℝ)
    (hrec : ∀ i k,
      μ[survivalIndicator (mark i) (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator (mark i) k|m] ω * p₀ i ω))
    (hp₀ : ∀ i ω, 0 ≤ p₀ i ω)
    (hp₁ : ∀ i ω, p₀ i ω < 1)
    (β Q : ℝ) (K : ℕ) (hK : 1 ≤ K) (hβ : 0 < β)
    (hq₀ : ∀ i ω, 0 ≤ q₀ i ω)
    (hqQ : ∀ i ω, q₀ i ω ≤ Q)
    (hp : ∀ i ω, p₀ i ω = 1 - Real.exp (-β * q₀ i ω)) :
    ∀ i, ∀ᵐ ω ∂μ,
      μ[(fun ω => processDecoder β (mark i) K ω ^ 2)|m] ω ≤
        Q^2 + Real.pi^2 / (6 * β^2) := by
  intro i
  have hsecond := conditional_capped_second (m₀ := m₀)
    μ (mark i) (hmark i) m hm (p₀ i) (hrec i)
    (hp₀ i) (hp₁ i) β hβ K
  exact hsecond.mono (fun ω h => by
    rw [h]
    exact capped_second_le (p₀ i ω) β (q₀ i ω) Q K
      hK hβ (hq₀ i ω) (hqQ i ω) (hp i ω))

/-- Conditional `G²` budget for the actual sequential decoder, with the
paper's primal `-∇U+q̂` and dual `-g` blocks. -/
theorem conditional_process_oracle_second_moment
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d r : ℕ}
    (mark : Fin d → ℕ → Ω → Bool)
    (hmark : ∀ i j, Measurable (mark i j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (p₀ q₀ : Fin d → Ω → ℝ)
    (hrec : ∀ i k,
      μ[survivalIndicator (mark i) (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator (mark i) k|m] ω * p₀ i ω))
    (hp₀ : ∀ i ω, 0 ≤ p₀ i ω)
    (hp₁ : ∀ i ω, p₀ i ω < 1)
    (β Q : ℝ) (K : ℕ) (hK : 1 ≤ K) (hβ : 0 < β)
    (hq₀ : ∀ i ω, 0 ≤ q₀ i ω)
    (hqQ : ∀ i ω, q₀ i ω ≤ Q)
    (hp : ∀ i ω, p₀ i ω = 1 - Real.exp (-β * q₀ i ω))
    (grad : Ω → Fin d → ℝ) (g : Ω → Fin r → ℝ)
    (H C : ℝ)
    (hFint : Integrable (fun ω => sqNorm (Fin.append
      (fun i => -grad ω i + processDecoder β (mark i) K ω)
      (fun j => -g ω j))) μ)
    (hY2int : ∀ i, Integrable
      (fun ω => processDecoder β (mark i) K ω ^ 2) μ)
    (hgrad : ∀ ω, sqNorm (grad ω) ≤ H^2)
    (hg : ∀ ω, sqNorm (g ω) ≤ C^2) :
    ∀ᵐ ω ∂μ,
      μ[(fun ω => sqNorm (Fin.append
        (fun i => -grad ω i + processDecoder β (mark i) K ω)
        (fun j => -g ω j)))|m] ω ≤
      2 * H^2 + 2 * (d : ℝ) * Q^2 +
        (d : ℝ) * Real.pi^2 / (3 * β^2) + C^2 := by
  have hcoord := conditional_vector_decoder_raw_second (m₀ := m₀)
    μ mark hmark m hm p₀ q₀ hrec hp₀ hp₁ β Q K hK hβ
    hq₀ hqQ hp
  exact conditional_oracle_second_moment (m₀ := m₀) μ m hm grad
    (fun ω i => processDecoder β (mark i) K ω) g H Q β C
    hFint hY2int hgrad hg hcoord

theorem conditional_vector_decoder_noise
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ}
    (mark : Fin d → ℕ → Ω → Bool)
    (hmark : ∀ i j, Measurable (mark i j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)]
    (p₀ q₀ : Fin d → Ω → ℝ)
    (hrec : ∀ i k,
      μ[survivalIndicator (mark i) (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator (mark i) k|m] ω * p₀ i ω))
    (hp₀ : ∀ i ω, 0 ≤ p₀ i ω)
    (hp₁ : ∀ i ω, p₀ i ω < 1)
    (β Q : ℝ) (K : ℕ) (hK : 1 ≤ K) (hβ : 0 < β)
    (hq₀ : ∀ i ω, 0 ≤ q₀ i ω)
    (hqQ : ∀ i ω, q₀ i ω ≤ Q)
    (hp : ∀ i ω, p₀ i ω = 1 - Real.exp (-β * q₀ i ω))
    (hYint : ∀ i, Integrable (processDecoder β (mark i) K) μ)
    (hY2int : ∀ i, Integrable
      (fun ω => processDecoder β (mark i) K ω ^ 2) μ)
    (haint : ∀ i, Integrable
      (fun ω => cappedMean (p₀ i ω) β K) μ)
    (ha2int : ∀ i, Integrable
      (fun ω => (cappedMean (p₀ i ω) β K)^2) μ)
    (hcrossint : ∀ i, Integrable (fun ω =>
      cappedMean (p₀ i ω) β K * processDecoder β (mark i) K ω) μ)
    (ha : ∀ i, StronglyMeasurable[m]
      (fun ω => cappedMean (p₀ i ω) β K)) :
    let ξ : Ω → Fin d → ℝ := fun ω i =>
      processDecoder β (mark i) K ω - cappedMean (p₀ i ω) β K
    Integrable (fun ω => sqNorm (ξ ω)) μ ∧
      (∀ i, μ[(fun ω => ξ ω i)|m] =ᵐ[μ] 0) ∧
      (∀ᵐ ω ∂μ,
        μ[(fun ω => sqNorm (ξ ω))|m] ω ≤
          (d : ℝ) * Real.pi^2 / (6 * β^2)) := by
  dsimp
  let ξ : Ω → Fin d → ℝ := fun ω i =>
    processDecoder β (mark i) K ω - cappedMean (p₀ i ω) β K
  have hscalar (i : Fin d) :=
    conditional_stationary_decoder_variance (m₀ := m₀)
      μ (mark i) (hmark i) m hm (p₀ i) (q₀ i)
      (hrec i) (hp₀ i) (hp₁ i) β Q K hK hβ
      (hq₀ i) (hqQ i) (hp i)
      (hYint i) (hY2int i) (haint i) (ha2int i)
      (hcrossint i) (ha i)
  have hξint (i : Fin d) : Integrable (fun ω => (ξ ω i)^2) μ := by
    have hpath : (fun ω => (ξ ω i)^2) =
        (fun ω => processDecoder β (mark i) K ω ^ 2) -
          (fun ω => 2 * (cappedMean (p₀ i ω) β K *
            processDecoder β (mark i) K ω)) +
          (fun ω => (cappedMean (p₀ i ω) β K)^2) := by
      funext ω
      dsimp [ξ]
      ring
    rw [hpath]
    exact ((hY2int i).sub ((hcrossint i).const_mul 2)).add
      (ha2int i)
  have hξsqint : Integrable (fun ω => sqNorm (ξ ω)) μ := by
    unfold sqNorm
    exact integrable_finset_sum _ (fun i _ => hξint i)
  have hzero : ∀ i, μ[(fun ω => ξ ω i)|m] =ᵐ[μ] 0 := by
    intro i
    exact (hscalar i).1
  have hvar_i : ∀ i, ∀ᵐ ω ∂μ,
      μ[(fun ω => (ξ ω i)^2)|m] ω ≤
        Real.pi^2 / (6 * β^2) := by
    intro i
    exact (hscalar i).2
  have hvar := @conditional_centered_budget Ω m₀ μ d m ξ hξint β
    hvar_i
  exact ⟨hξsqint, hzero, hvar⟩

end IndirectMultipliers.ConditionalProbeVector
