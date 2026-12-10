import IndirectMultipliers.ProbeProcessSecond
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Conditional moments of the actual sequential probe decoder on one shared
probability space, relative to an iteration-history sigma field. -/

namespace IndirectMultipliers.ConditionalProbeMoments

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess
open IndirectMultipliers.ProbeProcessMoments
open IndirectMultipliers.ProbeProcessSecond

noncomputable def conditionalSurvival {Ω : Type*}
    (p : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  fun ω => ∏ j ∈ Finset.range k, p j ω

/-- Conditional survival recursion is enough to identify the survival law
given the iteration history. Hazards may vary with both probe number and
history. -/
theorem conditional_survival
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (mark : ℕ → Ω → Bool) (p : ℕ → Ω → ℝ)
    (hrec : ∀ k,
      μ[survivalIndicator mark (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator mark k|m] ω * p k ω))
    (k : ℕ) :
    μ[survivalIndicator mark k|m] =ᵐ[μ]
      conditionalSurvival p k := by
  induction k with
  | zero =>
      have hzero : survivalIndicator mark 0 = (fun _ : Ω => (1 : ℝ)) := by
        funext ω
        simp [survivalIndicator, prefixMarks]
      rw [hzero, condExp_const (μ := μ) hm]
      exact Filter.Eventually.of_forall (fun ω => by
        simp [conditionalSurvival])
  | succ k ih =>
      exact ((hrec k).and ih).mono (fun ω h => by
        calc
          μ[survivalIndicator mark (k + 1)|m] ω =
              μ[survivalIndicator mark k|m] ω * p k ω := h.1
          _ = conditionalSurvival p k ω * p k ω := by rw [h.2]
          _ = conditionalSurvival p (k + 1) ω := by
            simp [conditionalSurvival, Finset.prod_range_succ])

private theorem conditional_const_mul
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω)
    (f : Ω → ℝ) (c : ℝ) :
    μ[(fun ω => c * f ω)|m] =ᵐ[μ]
      (fun ω => c * μ[f|m] ω) := by
  have h := condExp_smul (μ := μ) c f m
  have hfun : c • f = (fun ω => c * f ω) := by
    funext ω
    simp [Pi.smul_apply]
  rw [hfun] at h
  simpa only [Pi.smul_apply, smul_eq_mul] using h

private theorem conditional_weighted_survival_sum
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (m : MeasurableSpace Ω)
    (p : ℕ → Ω → ℝ)
    (hsurv : ∀ k, μ[survivalIndicator mark k|m] =ᵐ[μ]
      conditionalSurvival p k)
    (c : ℕ → ℝ) (K : ℕ) :
    μ[(fun ω => ∑ j ∈ Finset.range K,
      c j * survivalIndicator mark (j + 1) ω)|m] =ᵐ[μ]
      (fun ω => ∑ j ∈ Finset.range K,
        c j * conditionalSurvival p (j + 1) ω) := by
  have hint (j : ℕ) : Integrable
      (fun ω => c j * survivalIndicator mark (j + 1) ω) μ :=
    (@survivalIndicator_integrable Ω m₀ μ inferInstance mark hmark
      (j + 1)).const_mul _
  have hsum := condExp_finset_sum (s := Finset.range K)
    (f := fun j ω => c j * survivalIndicator mark (j + 1) ω)
    (fun j _ => hint j) m
  have hleft : (∑ j ∈ Finset.range K,
      fun ω => c j * survivalIndicator mark (j + 1) ω) =
      (fun ω => ∑ j ∈ Finset.range K,
        c j * survivalIndicator mark (j + 1) ω) := by
    funext ω
    simp only [Finset.sum_apply]
  have hright : (∑ j ∈ Finset.range K,
      μ[(fun ω => c j * survivalIndicator mark (j + 1) ω)|m]) =
      (fun ω => ∑ j ∈ Finset.range K,
        μ[(fun ω => c j * survivalIndicator mark (j + 1) ω)|m] ω) := by
    funext ω
    simp only [Finset.sum_apply]
  have hsum' : μ[(fun ω => ∑ j ∈ Finset.range K,
      c j * survivalIndicator mark (j + 1) ω)|m] =ᵐ[μ]
      (fun ω => ∑ j ∈ Finset.range K,
        μ[(fun ω => c j * survivalIndicator mark (j + 1) ω)|m] ω) := by
    simpa only [hleft, hright] using hsum
  have hterm (j : ℕ) :
      μ[(fun ω => c j * survivalIndicator mark (j + 1) ω)|m] =ᵐ[μ]
        (fun ω => c j * conditionalSurvival p (j + 1) ω) := by
    have hscale := conditional_const_mul (m₀ := m₀) μ m
      (survivalIndicator mark (j + 1)) (c j)
    exact (hscale.and (hsurv (j + 1))).mono (fun ω h => by
      calc
        μ[(fun ω => c j * survivalIndicator mark (j + 1) ω)|m] ω =
            c j * μ[survivalIndicator mark (j + 1)|m] ω := h.1
        _ = c j * conditionalSurvival p (j + 1) ω := by rw [h.2])
  have hall : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range K,
      μ[(fun ω => c j * survivalIndicator mark (j + 1) ω)|m] ω =
        c j * conditionalSurvival p (j + 1) ω := by
    exact (Finset.eventually_all (Finset.range K)).2
      (fun j _ => hterm j)
  exact (hsum'.and hall).mono (fun ω h => by
    rw [h.1]
    exact Finset.sum_congr rfl (fun j hj => h.2 j hj))

/-- Conditional first moment of the actual capped harmonic decoder. -/
theorem conditional_decoder_mean
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (p : ℕ → Ω → ℝ)
    (hrec : ∀ k,
      μ[survivalIndicator mark (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator mark k|m] ω * p k ω))
    (β : ℝ) (K : ℕ) :
    μ[processDecoder β mark K|m] =ᵐ[μ]
      (fun ω => ∑ j ∈ Finset.range K,
        conditionalSurvival p (j + 1) ω /
          (β * ((j : ℝ) + 1))) := by
  have hpath : processDecoder β mark K =
      (fun ω => ∑ j ∈ Finset.range K,
        (1 / (β * ((j : ℝ) + 1))) *
          survivalIndicator mark (j + 1) ω) := by
    funext ω
    simp only [processDecoder, processHarmonic, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hpath]
  have hsurv := conditional_survival (m₀ := m₀) μ m hm mark p hrec
  have hsum := conditional_weighted_survival_sum (m₀ := m₀)
    μ mark hmark m p
    hsurv (fun j => 1 / (β * ((j : ℝ) + 1))) K
  convert hsum using 1
  funext ω
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Conditional second moment of the actual capped harmonic decoder. -/
theorem conditional_decoder_second
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (p : ℕ → Ω → ℝ)
    (hrec : ∀ k,
      μ[survivalIndicator mark (k + 1)|m] =ᵐ[μ]
        (fun ω => μ[survivalIndicator mark k|m] ω * p k ω))
    (β : ℝ) (K : ℕ) :
    μ[(fun ω => processDecoder β mark K ω ^ 2)|m] =ᵐ[μ]
      (fun ω => ∑ j ∈ Finset.range K,
        conditionalSurvival p (j + 1) ω *
          (harmonicReal (j + 1)^2 - harmonicReal j^2) / β^2) := by
  have hpath : (fun ω => processDecoder β mark K ω ^ 2) =
      (fun ω => ∑ j ∈ Finset.range K,
        ((harmonicReal (j + 1)^2 - harmonicReal j^2) / β^2) *
          survivalIndicator mark (j + 1) ω) := by
    funext ω
    rw [processDecoder, mul_pow, processHarmonic_square_tail]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hpath]
  have hsurv := conditional_survival (m₀ := m₀) μ m hm mark p hrec
  have hsum := conditional_weighted_survival_sum (m₀ := m₀)
    μ mark hmark m p
    hsurv (fun j =>
      (harmonicReal (j + 1)^2 - harmonicReal j^2) / β^2) K
  convert hsum using 1
  funext ω
  apply Finset.sum_congr rfl
  intro j _
  ring

end IndirectMultipliers.ConditionalProbeMoments
