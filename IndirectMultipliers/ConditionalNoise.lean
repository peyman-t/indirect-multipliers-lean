import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The predictable-noise cancellation used by the stochastic gap proof. -/

namespace IndirectMultipliers.ConditionalNoise

open MeasureTheory

/-- If `g` has conditional mean zero and `f` is measurable with respect to
the conditioning history, then their integrable product has mean zero. -/
theorem predictable_product_mean_zero
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    [SigmaFinite (μ.trim hm)]
    (f g : Ω → ℝ)
    (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (f * g) μ)
    (hg : Integrable g μ)
    (hzero : μ[g|m] =ᵐ[μ] 0) :
    (∫ ω, f ω * g ω ∂μ) = 0 := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hf hfg hg
  have hpoint : (fun ω => f ω * μ[g|m] ω) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [hzero] with ω hz
    simp [hz]
  calc
    (∫ ω, f ω * g ω ∂μ) = ∫ ω, μ[f * g|m] ω ∂μ :=
      (integral_condExp (μ := μ) (m := m) (f := f * g) hm).symm
    _ = ∫ ω, f ω * μ[g|m] ω ∂μ := integral_congr_ae hpull
    _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae hpoint
    _ = 0 := by simp

/-- Applying predictable cancellation coordinatewise yields the zero-mean
finite martingale term appearing in the saddle-gap supremum argument. -/
theorem finite_predictable_noise_sum_mean_zero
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
    (∫ ω, ∑ t : Fin T, ∑ i : Fin d,
      (z t ω i - z₀ i) * ξ t ω i ∂μ) = 0 := by
  have hsingle (t : Fin T) (i : Fin d) :
      (∫ ω, (z t ω i - z₀ i) * ξ t ω i ∂μ) = 0 := by
    letI : SigmaFinite (μ.trim (hm t)) := hsigma t
    exact predictable_product_mean_zero μ (m t) (hm t)
      (fun ω => z t ω i - z₀ i) (fun ω => ξ t ω i)
      (hpred t i) (hprod t i) (hξ t i) (hzero t i)
  have hinner (t : Fin T) :
      Integrable (fun ω => ∑ i : Fin d,
        (z t ω i - z₀ i) * ξ t ω i) μ :=
    integrable_finset_sum _ (fun i _ => hprod t i)
  rw [integral_finset_sum Finset.univ (fun t _ => hinner t)]
  simp_rw [integral_finset_sum Finset.univ (fun i _ => hprod _ i)]
  simp [hsingle]

end IndirectMultipliers.ConditionalNoise
