import IndirectMultipliers.ProbeProcessMoments

/-! The capped decoder's actual second moment under conditional probes. -/

namespace IndirectMultipliers.ProbeProcessSecond

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess
open IndirectMultipliers.ProbeProcessMoments
open IndirectMultipliers.DriftSecondMoment

variable {Ω : Type*}

private theorem survivalIndicator_of_mem (mark : ℕ → Ω → Bool)
    (k : ℕ) (ω : Ω) (h : ω ∈ prefixMarks mark k) :
    survivalIndicator mark k ω = 1 := by
  simp [survivalIndicator, h]

private theorem survivalIndicator_of_not_mem (mark : ℕ → Ω → Bool)
    (k : ℕ) (ω : Ω) (h : ω ∉ prefixMarks mark k) :
    survivalIndicator mark k ω = 0 := by
  simp [survivalIndicator, h]

private theorem processHarmonic_succ (mark : ℕ → Ω → Bool)
    (K : ℕ) (ω : Ω) :
    processHarmonic mark (K + 1) ω = processHarmonic mark K ω +
      (1 / ((K : ℝ) + 1)) * survivalIndicator mark (K + 1) ω := by
  simp [processHarmonic, Finset.sum_range_succ]

private theorem processHarmonic_of_prefix (mark : ℕ → Ω → Bool)
    (K : ℕ) (ω : Ω) (h : ω ∈ prefixMarks mark K) :
    processHarmonic mark K ω = harmonicReal K := by
  unfold processHarmonic harmonicReal
  apply Finset.sum_congr rfl
  intro j hj
  have hjK : j + 1 ≤ K := Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
  have hjmem : ω ∈ prefixMarks mark (j + 1) :=
    prefixMarks_antitone mark hjK h
  rw [survivalIndicator_of_mem mark (j + 1) ω hjmem]
  ring

/-- The squared harmonic run is a sum of survival indicators times squared
harmonic increments. This is a pathwise identity, requiring no independence. -/
theorem processHarmonic_square_tail (mark : ℕ → Ω → Bool)
    (K : ℕ) (ω : Ω) :
    processHarmonic mark K ω ^ 2 =
      ∑ j ∈ Finset.range K, survivalIndicator mark (j + 1) ω *
        (harmonicReal (j + 1) ^ 2 - harmonicReal j ^ 2) := by
  induction K with
  | zero => simp [processHarmonic]
  | succ K ih =>
      rw [processHarmonic_succ, Finset.sum_range_succ, ← ih]
      by_cases hmem : ω ∈ prefixMarks mark (K + 1)
      · have hK : ω ∈ prefixMarks mark K :=
          prefixMarks_succ_subset mark K hmem
        rw [survivalIndicator_of_mem mark (K + 1) ω hmem,
          processHarmonic_of_prefix mark K ω hK,
          harmonicReal_succ K]
        ring
      · rw [survivalIndicator_of_not_mem mark (K + 1) ω hmem]
        ring

/-- The finite second-moment expression in `DriftSecondMoment` is the actual
integral of the squared capped harmonic run. -/
theorem process_harmonic_second_mean [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k) (K : ℕ) :
    (∫ ω, processHarmonic mark K ω ^ 2 ∂μ) =
      cappedHarmonicSecond p K := by
  let Δ : ℕ → ℝ := fun j => harmonicReal (j + 1) ^ 2 - harmonicReal j ^ 2
  have hfun : (fun ω => processHarmonic mark K ω ^ 2) =
      (fun ω => ∑ j ∈ Finset.range K,
        survivalIndicator mark (j + 1) ω * Δ j) := by
    funext ω
    exact processHarmonic_square_tail mark K ω
  have hint (j : ℕ) : Integrable
      (fun ω => survivalIndicator mark (j + 1) ω * Δ j) μ :=
    (survivalIndicator_integrable μ mark hmark (j + 1)).mul_const _
  have hsum := integral_finset_sum (Finset.range K) (fun j _ => hint j)
  calc
    (∫ ω, processHarmonic mark K ω ^ 2 ∂μ) =
        ∑ j ∈ Finset.range K,
          survival p (j + 1) * Δ j := by
      rw [hfun, hsum]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_mul_const, integral_survivalIndicator μ mark hmark (j + 1),
        prefix_probability_eq_survival μ mark p hcond (j + 1)]
    _ = cappedHarmonicSecond p K := by
      simpa [Δ] using (capped_second_tail_sum p K).symm

theorem process_decoder_second_mean [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (mark : ℕ → Ω → Bool)
    (hmark : ∀ j, Measurable (mark j)) (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k)
    (β : ℝ) (hβ : β ≠ 0) (K : ℕ) :
    (∫ ω, processDecoder β mark K ω ^ 2 ∂μ) =
      cappedDecodedSecond β p K := by
  have hfun : (fun ω => processDecoder β mark K ω ^ 2) =
      (fun ω => (1 / β) ^ 2 * processHarmonic mark K ω ^ 2) := by
    funext ω
    simp [processDecoder]
    ring
  rw [hfun, integral_const_mul,
    process_harmonic_second_mean μ mark hmark p hcond K,
    cappedDecodedSecond_eq β p K hβ]
  rw [div_pow]
  ring

end IndirectMultipliers.ProbeProcessSecond
