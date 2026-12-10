import IndirectMultipliers.ProbeProcess
import IndirectMultipliers.DriftSecondMoment

/-! Actual integrals of the capped sequential probe process. -/

namespace IndirectMultipliers.ProbeProcessMoments

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def survivalIndicator (mark : ℕ → Ω → Bool) (k : ℕ) : Ω → ℝ :=
  (prefixMarks mark k).indicator (fun _ => 1)

theorem survivalIndicator_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j)) (k : ℕ) :
    Integrable (survivalIndicator mark k) μ :=
  (integrable_const (1 : ℝ)).indicator (prefixMarks_measurable mark hmark k)

theorem integral_survivalIndicator (μ : Measure Ω)
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j)) (k : ℕ) :
    (∫ ω, survivalIndicator mark k ω ∂μ) = μ.real (prefixMarks mark k) :=
  integral_indicator_one (prefixMarks_measurable mark hmark k)

/-- Number of probes sent: probe `j` is sent iff all preceding `j`
probes marked. -/
noncomputable def processProbeCount (mark : ℕ → Ω → Bool) (K : ℕ) : Ω → ℝ :=
  fun ω => ∑ j ∈ Finset.range K, survivalIndicator mark j ω

/-- The harmonic decoder before division by the scale. -/
noncomputable def processHarmonic (mark : ℕ → Ω → Bool) (K : ℕ) : Ω → ℝ :=
  fun ω => ∑ j ∈ Finset.range K,
    (1 / ((j : ℝ) + 1)) * survivalIndicator mark (j + 1) ω

noncomputable def processDecoder (β : ℝ) (mark : ℕ → Ω → Bool)
    (K : ℕ) : Ω → ℝ :=
  fun ω => (1 / β) * processHarmonic mark K ω

theorem process_probe_count_mean (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k) (K : ℕ) :
    (∫ ω, processProbeCount mark K ω ∂μ) =
      ∑ j ∈ Finset.range K, survival p j := by
  have hsum := integral_finset_sum (Finset.range K)
    (fun j _ => survivalIndicator_integrable μ mark hmark j)
  simp only [processProbeCount] at hsum ⊢
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_survivalIndicator μ mark hmark j]
  exact prefix_probability_eq_survival μ mark p hcond j

theorem process_harmonic_mean (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k) (K : ℕ) :
    (∫ ω, processHarmonic mark K ω ∂μ) =
      ∑ j ∈ Finset.range K, survival p (j + 1) / ((j : ℝ) + 1) := by
  have hint (j : ℕ) : Integrable
      (fun ω => (1 / ((j : ℝ) + 1)) * survivalIndicator mark (j + 1) ω) μ :=
    (survivalIndicator_integrable μ mark hmark (j + 1)).const_mul _
  have hsum := integral_finset_sum (Finset.range K) (fun j _ => hint j)
  simp only [processHarmonic] at hsum ⊢
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_survivalIndicator μ mark hmark (j + 1),
    prefix_probability_eq_survival μ mark p hcond (j + 1)]
  ring

end IndirectMultipliers.ProbeProcessMoments
