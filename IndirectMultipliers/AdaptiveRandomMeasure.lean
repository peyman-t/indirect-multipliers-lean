import IndirectMultipliers.AdaptiveBinary
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
An arbitrary probability mixture of deterministic adaptive scale policies
inherits the uniform KL upper bound. This covers continuously distributed
pre-sampled policy seeds once their induced tree law is measurable. The
construction of that law from history-dependent real-valued kernels, and its
joint observation-law KL chain, remain separate measure-theoretic bridges.
-/

namespace IndirectMultipliers.AdaptiveBinary

open MeasureTheory

theorem random_tree_mean_KL_upper {n : ℕ}
    [MeasurableSpace (PositivePolicyTree n)]
    (ρ : Measure (PositivePolicyTree n)) [IsProbabilityMeasure ρ]
    (q δ : ℝ) (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hInt : Integrable (fun tree => pathKL (pairedWeights tree q δ)) ρ) :
    (∫ tree, pathKL (pairedWeights tree q δ) ∂ρ) ≤
      (n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2 := by
  have hbound (tree : PositivePolicyTree n) :
      pathKL (pairedWeights tree q δ) ≤
        (n : ℝ) * Real.sqrt 6 * (δ / q) ^ 2 :=
    adaptive_tree_KL_upper tree q δ hq hδ hδq
  have h := integral_mono hInt (integrable_const _) hbound
  simpa using h

end IndirectMultipliers.AdaptiveBinary
