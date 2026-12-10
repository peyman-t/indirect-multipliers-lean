import IndirectMultipliers.StochasticGap
import Mathlib.Probability.Variance

/-! Coordinate moments and cross-product integrability from vector second moments. -/

namespace IndirectMultipliers.PairMoment

open MeasureTheory
open IndirectMultipliers.ProjectedRegret

theorem noise_coordinate_moments_of_sqnorm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {T d : ℕ} (ξ : Fin T → Ω → Fin d → ℝ)
    (hmeas : ∀ t i, AEStronglyMeasurable (fun ω => ξ t ω i) μ)
    (hsqnorm : ∀ t, Integrable (fun ω => sqNorm (ξ t ω)) μ) :
    (∀ t i, MemLp (fun ω => ξ t ω i) 2 μ) ∧
      (∀ s t i, Integrable (fun ω => ξ s ω i * ξ t ω i) μ) := by
  have hsq (t : Fin T) (i : Fin d) :
      Integrable (fun ω => (ξ t ω i) ^ 2) μ := by
    have hmeas_sq : AEStronglyMeasurable
        (fun ω => (ξ t ω i) ^ 2) μ :=
      (continuous_pow 2).comp_aestronglyMeasurable (hmeas t i)
    apply Integrable.mono' (hsqnorm t) hmeas_sq
    filter_upwards [] with ω
    have hsingle : (ξ t ω i) ^ 2 ≤ sqNorm (ξ t ω) := by
      unfold sqNorm
      exact Finset.single_le_sum
        (fun j _ => sq_nonneg (ξ t ω j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (ξ t ω i))]
    exact hsingle
  have hlp (t : Fin T) (i : Fin d) :
      MemLp (fun ω => ξ t ω i) 2 μ :=
    (memLp_two_iff_integrable_sq (hmeas t i)).2 (hsq t i)
  constructor
  · exact hlp
  · intro s t i
    exact (hlp s i).integrable_mul (hlp t i)

end IndirectMultipliers.PairMoment
