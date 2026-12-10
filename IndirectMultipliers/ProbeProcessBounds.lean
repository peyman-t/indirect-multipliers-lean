import IndirectMultipliers.ProbeProcessSecond
import IndirectMultipliers.FeedbackVolume

/-! The manuscript's drift, cost, and second-moment bounds for actual probes. -/

namespace IndirectMultipliers.ProbeProcessBounds

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess
open IndirectMultipliers.ProbeProcessMoments
open IndirectMultipliers.ProbeProcessSecond
open IndirectMultipliers.DriftSecondMoment
open IndirectMultipliers.FeedbackVolume

variable {Ω : Type*} [MeasurableSpace Ω]

theorem process_decoder_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k)
    (β : ℝ) (hβ : 0 < β) (K : ℕ) :
    (∫ ω, processDecoder β mark K ω ∂μ) = cappedHarmonic β p K := by
  have hfun : processDecoder β mark K =
      fun ω => (1 / β) * processHarmonic mark K ω := rfl
  rw [hfun, integral_const_mul,
    process_harmonic_mean μ mark hmark p hcond K]
  unfold cappedHarmonic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hjne : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem process_expected_probe_bound (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ) (K : ℕ) :
    (∫ ω, processProbeCount mark K ω ∂μ) ≤ 1 / (1 - ρ) := by
  rw [process_probe_count_mean μ mark hmark p hcond K]
  exact capped_probe_count_bound ρ p hρ₀ hρ₁ hp K

/-- At fixed scale `β = 1/Q`, the uniform hazard cap is `1-e⁻¹`, yielding at
most `e` expected observed probe bits for the actual sequential process. -/
theorem process_expected_probe_le_e (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1 - Real.exp (-1))
    (K : ℕ) :
    (∫ ω, processProbeCount mark K ω ∂μ) ≤ Real.exp 1 := by
  have hρ₀ : 0 ≤ 1 - Real.exp (-1) := by
    have h := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
    have h' : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_zero] at h
      exact h
    linarith
  have hρ₁ : 1 - Real.exp (-1) < 1 := by
    have := Real.exp_pos (-1)
    linarith
  have h := process_expected_probe_bound μ mark hmark p hcond
    (1 - Real.exp (-1)) hρ₀ hρ₁ hp K
  have heq : 1 / (1 - (1 - Real.exp (-1))) = Real.exp 1 := by
    simp [Real.exp_neg]
  rwa [heq] at h

omit [MeasurableSpace Ω] in
private theorem survivalIndicator_le_one (mark : ℕ → Ω → Bool)
    (k : ℕ) (ω : Ω) : survivalIndicator mark k ω ≤ 1 := by
  by_cases h : ω ∈ prefixMarks mark k <;> simp [survivalIndicator, h]

omit [MeasurableSpace Ω] in
theorem process_probe_count_le_cap (mark : ℕ → Ω → Bool)
    (K : ℕ) (ω : Ω) : processProbeCount mark K ω ≤ (K : ℝ) := by
  unfold processProbeCount
  calc
    (∑ j ∈ Finset.range K, survivalIndicator mark j ω) ≤
        ∑ _j ∈ Finset.range K, (1 : ℝ) :=
      Finset.sum_le_sum (fun j _ => survivalIndicator_le_one mark j ω)
    _ = (K : ℝ) := by simp

/- Direct worst-case payload count for `T` rounds and `d` coordinates of the
sequential process; no independence across rounds or coordinates is needed. -/
omit [MeasurableSpace Ω] in
theorem total_process_payload_le
    {T d : ℕ} (mark : Fin T → Fin d → ℕ → Ω → Bool)
    (K : ℕ) (ω : Ω) :
    (∑ t : Fin T, ∑ i : Fin d,
      processProbeCount (mark t i) K ω) ≤
      (T : ℝ) * (d : ℝ) * K := by
  exact total_expected_payload_le
    (fun t i => processProbeCount (mark t i) K ω) (K : ℝ)
    (fun t i => process_probe_count_le_cap (mark t i) K ω)

theorem process_drift_bias (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k)
    (β v ρ p₀ q₀ : ℝ) (K : ℕ)
    (hβ : 0 < β) (hv : 0 ≤ v) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * v * ((j : ℝ) + 1))
    (hrelation : p₀ = 1 - Real.exp (-β * q₀)) :
    |(∫ ω, processDecoder β mark K ω ∂μ) - q₀| ≤
      ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) +
        v * min ((K : ℝ) * (K + 3) / 4) ((2 - ρ) / (2 * (1 - ρ)^2)) := by
  rw [process_decoder_mean μ mark hmark p hcond β hβ K]
  exact capped_harmonic_drift_binary β v ρ p₀ q₀ p K
    hβ hv hρ₀ hρ₁ hp₀ hp hδ hrelation

theorem process_decoded_second_bound (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k)
    (β ρ : ℝ) (K : ℕ) (hβ : 0 < β)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ) :
    (∫ ω, processDecoder β mark K ω ^ 2 ∂μ) ≤
      ((-Real.log (1 - ρ)) ^ 2 + li2Series ρ) / β ^ 2 := by
  rw [process_decoder_second_mean μ mark hmark p hcond β (ne_of_gt hβ) K]
  exact capped_decoded_second_bound β ρ p K hβ hρ₀ hρ₁ hp

end IndirectMultipliers.ProbeProcessBounds
