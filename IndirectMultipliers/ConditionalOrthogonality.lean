import IndirectMultipliers.ConditionalNoise

/-! Martingale-difference conditional means imply pairwise noise orthogonality. -/

namespace IndirectMultipliers.ConditionalOrthogonality

open MeasureTheory
open IndirectMultipliers.ConditionalNoise

theorem finite_noise_pairwise_orthogonal
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    {T d : ℕ} (m : Fin T → MeasurableSpace Ω)
    (hm : ∀ t, m t ≤ m₀)
    (hsigma : ∀ t, SigmaFinite (μ.trim (hm t)))
    (ξ : Fin T → Ω → Fin d → ℝ)
    (hadapt : ∀ s t i, s < t → StronglyMeasurable[m t]
      (fun ω => ξ s ω i))
    (hξ : ∀ t i, Integrable (fun ω => ξ t ω i) μ)
    (hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ)
    (hzero : ∀ t i, μ[(fun ω => ξ t ω i)|m t] =ᵐ[μ] 0) :
    ∀ s t i, s ≠ t →
      (∫ ω, ξ s ω i * ξ t ω i ∂μ) = 0 := by
  intro s t i hne
  rcases lt_trichotomy s t with hst | heq | hts
  · letI : SigmaFinite (μ.trim (hm t)) := hsigma t
    exact predictable_product_mean_zero μ (m t) (hm t)
      (fun ω => ξ s ω i) (fun ω => ξ t ω i)
      (hadapt s t i hst) (hpair s t i) (hξ t i) (hzero t i)
  · exact False.elim (hne heq)
  · letI : SigmaFinite (μ.trim (hm s)) := hsigma s
    have h := predictable_product_mean_zero μ (m s) (hm s)
      (fun ω => ξ t ω i) (fun ω => ξ s ω i)
      (hadapt t s i hts) (hpair t s i) (hξ s i) (hzero s i)
    simpa only [mul_comm] using h

end IndirectMultipliers.ConditionalOrthogonality
