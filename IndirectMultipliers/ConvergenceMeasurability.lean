import IndirectMultipliers.LinearizedSupMeasurability
import IndirectMultipliers.RestrictedGapMeasurability

/-! The continuity and measurability premises of the finite-time gap assembly. -/

namespace IndirectMultipliers.ConvergenceMeasurability

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.SaddleJensen

/-- Compact primal and dual sets, a continuous Lagrangian and encoding, and
measurable finite-horizon iterates close both value-function measurability
premises in `ConvergenceAssembly.expected_restricted_gap_bound`. -/
theorem convergence_value_measurability
    {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    {T p q d : ℕ}
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (L : (Fin p → ℝ) → (Fin q → ℝ) → ℝ)
    (hX : IsCompact X) (hΛ : IsCompact Λ)
    (hL : Continuous (fun a : (Fin p → ℝ) × (Fin q → ℝ) =>
      L a.1 a.2))
    (x : Fin T → Ω → Fin p → ℝ)
    (lam : Fin T → Ω → Fin q → ℝ)
    (hx : ∀ t, Measurable (x t))
    (hlam : ∀ t, Measurable (lam t))
    (encode : (Fin p → ℝ) → (Fin q → ℝ) → Fin d → ℝ)
    (hencode : Continuous (Function.uncurry encode))
    (Z : Set (Fin d → ℝ))
    (hZ : Z = {w | ∃ u ∈ X, ∃ v ∈ Λ, w = encode u v})
    (z₀ : Fin d → ℝ)
    (m : Fin T → MeasurableSpace Ω) (hm : ∀ t, m t ≤ m₀)
    (F Fhat b ξ z : Fin T → Ω → Fin d → ℝ)
    (horacle : ∀ t ω i,
      Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hFhat : ∀ t i,
      AEStronglyMeasurable (fun ω => Fhat t ω i) μ)
    (hb : ∀ t i,
      AEStronglyMeasurable (fun ω => b t ω i) μ)
    (hξ : ∀ t i,
      AEStronglyMeasurable (fun ω => ξ t ω i) μ)
    (hpred : ∀ t i, StronglyMeasurable[m t]
      (fun ω => z t ω i - z₀ i)) :
    (∀ ω, ContinuousOn
      (fun u => L u (average (fun t => lam t ω))) X) ∧
    (∀ ω, ContinuousOn
      (fun v => L (average (fun t => x t ω)) v) Λ) ∧
    AEStronglyMeasurable (linearizedSup Z F z) μ ∧
    AEStronglyMeasurable (fun ω =>
      restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω))) μ := by
  constructor
  · intro ω
    exact (hL.comp (continuous_id.prodMk continuous_const)).continuousOn
  constructor
  · intro ω
    exact (hL.comp (continuous_const.prodMk continuous_id)).continuousOn
  constructor
  · exact IndirectMultipliers.LinearizedSupMeasurability.encoded_linearizedSup_aestronglyMeasurable
        μ X Λ hX hΛ encode hencode Z hZ z₀ m hm
        F Fhat b ξ z horacle hFhat hb hξ hpred
  · exact (IndirectMultipliers.RestrictedGapMeasurability.restrictedGap_measurable_fin_average
        X Λ L hX hΛ hL
        x lam hx hlam).aestronglyMeasurable

end IndirectMultipliers.ConvergenceMeasurability
