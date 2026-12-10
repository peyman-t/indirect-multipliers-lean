import IndirectMultipliers.ConditionalNoise
import IndirectMultipliers.ExpectedGapBound

/-! Bridge from conditional mean-zero to the exact predictable dot-product
premises of the expected saddle-gap estimate. -/

namespace IndirectMultipliers.PredictableDot

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.ConditionalNoise

theorem predictable_dot_sum_integrable_and_zero
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    {T d : ℕ} (m : Fin T → MeasurableSpace Ω)
    (hm : ∀ t, m t ≤ m₀)
    (hsigma : ∀ t, SigmaFinite (μ.trim (hm t)))
    (z ξ : Fin T → Ω → Fin d → ℝ) (z₀ : Fin d → ℝ)
    (hpred : ∀ t i, StronglyMeasurable[m t]
      (fun ω => z t ω i - z₀ i))
    (hξ : ∀ t i, Integrable (fun ω => ξ t ω i) μ)
    (hprod : ∀ t i, Integrable
      (fun ω => (z t ω i - z₀ i) * ξ t ω i) μ)
    (hzero : ∀ t i, μ[(fun ω => ξ t ω i)|m t] =ᵐ[μ] 0) :
    Integrable (fun ω => ∑ t : Fin T,
      dot (ξ t ω) (fun i => z t ω i - z₀ i)) μ ∧
    (∫ ω, ∑ t : Fin T,
      dot (ξ t ω) (fun i => z t ω i - z₀ i) ∂μ) = 0 := by
  have hsingle (t : Fin T) (i : Fin d) :
      Integrable (fun ω => ξ t ω i * (z t ω i - z₀ i)) μ := by
    simpa only [mul_comm] using hprod t i
  have hdot (t : Fin T) :
      Integrable (fun ω => dot (ξ t ω)
        (fun i => z t ω i - z₀ i)) μ := by
    change Integrable (fun ω => ∑ i : Fin d,
      ξ t ω i * (z t ω i - z₀ i)) μ
    exact integrable_finset_sum _ (fun i _ => hsingle t i)
  have hint : Integrable (fun ω => ∑ t : Fin T,
      dot (ξ t ω) (fun i => z t ω i - z₀ i)) μ :=
    integrable_finset_sum _ (fun t _ => hdot t)
  have hbase := finite_predictable_noise_sum_mean_zero μ m hm hsigma z ξ z₀
    hpred hξ hprod hzero
  have hfun : (fun ω => ∑ t : Fin T,
      dot (ξ t ω) (fun i => z t ω i - z₀ i)) =
      (fun ω => ∑ t : Fin T, ∑ i : Fin d,
        (z t ω i - z₀ i) * ξ t ω i) := by
    funext ω
    apply Finset.sum_congr rfl
    intro t _
    unfold dot
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · exact hint
  · rw [hfun]
    exact hbase

end IndirectMultipliers.PredictableDot
