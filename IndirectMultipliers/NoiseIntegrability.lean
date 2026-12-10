import IndirectMultipliers.StochasticGap

/-! Integrability consequences of the finite-horizon pairwise noise moments. -/

namespace IndirectMultipliers.NoiseIntegrability

open MeasureTheory
open IndirectMultipliers.ProjectedRegret

theorem summed_noise_sqnorm_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d : ℕ} (ξ : Fin T → Ω → Fin d → ℝ)
    (hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ) :
    Integrable (fun ω =>
      sqNorm (fun i => ∑ t : Fin T, ξ t ω i)) μ := by
  have hcoord (i : Fin d) :
      Integrable (fun ω => (∑ t : Fin T, ξ t ω i) ^ 2) μ := by
    have hdouble : Integrable
        (fun ω => ∑ s : Fin T, ∑ t : Fin T,
          ξ s ω i * ξ t ω i) μ :=
      integrable_finset_sum _ (fun s _ =>
        integrable_finset_sum _ (fun t _ => hpair s t i))
    convert hdouble using 1
    funext ω
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
  change Integrable (fun ω => ∑ i : Fin d,
    (∑ t : Fin T, ξ t ω i) ^ 2) μ
  exact integrable_finset_sum _ (fun i _ => hcoord i)

theorem summed_noise_norm_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {T d : ℕ} (ξ : Fin T → Ω → Fin d → ℝ)
    (hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ) :
    Integrable (fun ω =>
      Real.sqrt (sqNorm (fun i => ∑ t : Fin T, ξ t ω i))) μ := by
  let q : Ω → ℝ := fun ω =>
    sqNorm (fun i => ∑ t : Fin T, ξ t ω i)
  have hq : Integrable q μ :=
    summed_noise_sqnorm_integrable μ ξ hpair
  have hmeas : AEStronglyMeasurable (fun ω => Real.sqrt (q ω)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hq.aestronglyMeasurable
  have hbound (ω : Ω) : ‖Real.sqrt (q ω)‖ ≤ 1 + q ω := by
    have hq_nonneg : 0 ≤ q ω := sqNorm_nonneg _
    have hsqrt_nonneg : 0 ≤ Real.sqrt (q ω) := Real.sqrt_nonneg _
    have hsqrt_sq := Real.sq_sqrt hq_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hsqrt_nonneg]
    nlinarith [sq_nonneg (Real.sqrt (q ω) - 1)]
  exact Integrable.mono' ((integrable_const 1).add hq) hmeas
    (Filter.Eventually.of_forall hbound)

end IndirectMultipliers.NoiseIntegrability
