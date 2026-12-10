import IndirectMultipliers.StochasticGap
import IndirectMultipliers.FiniteTimeGap

/-! Assembly of the finite-time constant once the pathwise saddle-to-linearized
comparison and the oracle integrability hypotheses are supplied. -/

namespace IndirectMultipliers.ExpectedGapBound

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.FiniteTimeGap

theorem expected_gap_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T d : ℕ} (hT : 0 < T)
    (Z : Set (Fin d → ℝ)) (hZ : Z.Nonempty)
    (z₀ : Fin d → ℝ) (F Fhat b ξ z : Fin T → Ω → Fin d → ℝ)
    (C gap : Ω → ℝ) (η D G bias V : ℝ)
    (hη : 0 < η) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (horacle : ∀ t ω i,
      Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hregret : ∀ ω u, u ∈ Z →
      (∑ t : Fin T, dot (Fhat t ω) (fun i => z t ω i - u i)) ≤ C ω)
    (hbias : ∀ ω u, u ∈ Z →
      -(∑ t : Fin T, dot (b t ω) (fun i => z t ω i - u i)) ≤
        (T : ℝ) * D * bias)
    (hdiam : ∀ u ∈ Z,
      Real.sqrt (sqNorm (fun i => u i - z₀ i)) ≤ D)
    (hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ)
    (horth : ∀ s t i, s ≠ t →
      (∫ ω, ξ s ω i * ξ t ω i ∂μ) = 0)
    (hvar : ∀ t, (∫ ω, sqNorm (ξ t ω) ∂μ) ≤ V)
    (hq_int : Integrable
      (fun ω => sqNorm (fun i => ∑ t : Fin T, ξ t ω i)) μ)
    (hsqrt_int : Integrable
      (fun ω => Real.sqrt (sqNorm (fun i => ∑ t : Fin T, ξ t ω i))) μ)
    (hsup_int : Integrable (linearizedSup Z F z) μ)
    (hC_int : Integrable C μ)
    (hCmean : (∫ ω, C ω ∂μ) ≤
      D ^ 2 / (2 * η) + η * (T : ℝ) * G ^ 2 / 2)
    (hpred_int : Integrable
      (fun ω => ∑ t : Fin T,
        dot (ξ t ω) (fun i => z t ω i - z₀ i)) μ)
    (hpred_zero :
      (∫ ω, ∑ t : Fin T,
        dot (ξ t ω) (fun i => z t ω i - z₀ i) ∂μ) = 0)
    (hgap_int : Integrable gap μ)
    (hgap_path : ∀ ω,
      gap ω ≤ linearizedSup Z F z ω / (T : ℝ)) :
    (∫ ω, gap ω ∂μ) ≤
      D ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 +
        D * Real.sqrt (V / (T : ℝ)) + D * bias := by
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hlinear := expected_linearized_sup μ Z hZ z₀ F Fhat b ξ z C
    (D ^ 2 / (2 * η) + η * (T : ℝ) * G ^ 2 / 2)
    D bias V hD horacle hregret hbias hdiam hpair horth hvar
    hq_int hsqrt_int hsup_int hC_int hCmean hpred_int hpred_zero
  have hscale : (∫ ω, gap ω ∂μ) ≤
      (∫ ω, linearizedSup Z F z ω ∂μ) / (T : ℝ) := by
    have hpoint : ∀ ω, gap ω ≤
        (1 / (T : ℝ)) * linearizedSup Z F z ω := by
      intro ω
      simpa [div_eq_mul_inv, mul_comm] using hgap_path ω
    have hint : Integrable
        (fun ω => (1 / (T : ℝ)) * linearizedSup Z F z ω) μ :=
      hsup_int.const_mul _
    have hmono := integral_mono_ae hgap_int hint
      (Filter.Eventually.of_forall hpoint)
    simpa [integral_const_mul, div_eq_mul_inv, mul_comm] using hmono
  calc
    (∫ ω, gap ω ∂μ) ≤
        (∫ ω, linearizedSup Z F z ω ∂μ) / (T : ℝ) := hscale
    _ ≤ (D ^ 2 / (2 * η) + η * (T : ℝ) * G ^ 2 / 2 +
        (T : ℝ) * D * bias + D * Real.sqrt ((T : ℝ) * V)) / (T : ℝ) :=
      div_le_div_of_nonneg_right hlinear hTreal.le
    _ = D ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 +
        D * Real.sqrt (V / (T : ℝ)) + D * bias :=
      gap_bound_algebra (T : ℝ) D η G V bias hTreal hη hV

end IndirectMultipliers.ExpectedGapBound
