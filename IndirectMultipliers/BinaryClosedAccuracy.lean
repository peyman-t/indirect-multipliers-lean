import IndirectMultipliers.BinaryGapAccuracy
import IndirectMultipliers.BinaryOracleConditional
import IndirectMultipliers.ConvergenceContinuousOn

/-! Direct specialization of the closed stochastic saddle theorem to the
binary decoder's explicit budgets and finite payload horizon. -/

namespace IndirectMultipliers.BinaryClosedAccuracy

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.SaddleJensen
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.FeedbackAsymptotic
open IndirectMultipliers.BinaryGapAccuracy

noncomputable def binaryStep (T : ℕ) (D G : ℝ) : ℝ :=
  D / (G * Real.sqrt (T : ℝ))

noncomputable def binaryBias (p : ℕ) (β ρ : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt (p : ℝ) *
    (ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)))

/-- A direct ConvergenceClosed invocation. The three conditional oracle
premises are exactly the conclusions of the binary budget lemmas once a
conditional decoder law has been supplied. -/
theorem accuracy_from_closed_binary_oracle
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T p q d : ℕ}
    (D G H Q C β ρ ε : ℝ)
    (hTdef : T = accuracyIterations
      (rateCoefficient p D G β ρ ^ 2) ε)
    (hD : 0 < D) (hG : 0 < G) (hβ : 0 < β)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (_hGsq : G ^ 2 = 2 * H ^ 2 + 2 * (p : ℝ) * Q ^ 2 +
      (p : ℝ) * Real.pi ^ 2 / (3 * β ^ 2) + C ^ 2)
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (L : (Fin p → ℝ) → (Fin q → ℝ) → ℝ)
    (hX : X.Nonempty) (hΛ : Λ.Nonempty)
    (hXcompact : IsCompact X) (hΛcompact : IsCompact Λ)
    (hL : ContinuousOn (fun a : (Fin p → ℝ) × (Fin q → ℝ) =>
      L a.1 a.2) (X ×ˢ Λ))
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (x : Fin T → Ω → Fin p → ℝ)
    (lam : Fin T → Ω → Fin q → ℝ)
    (hx : ∀ t ω, x t ω ∈ X)
    (hlam : ∀ t ω, lam t ω ∈ Λ)
    (hxmeas : ∀ t, Measurable (x t))
    (hlammeas : ∀ t, Measurable (lam t))
    (encode : (Fin p → ℝ) → (Fin q → ℝ) → Fin d → ℝ)
    (hencode_cont : Continuous (Function.uncurry encode))
    (Z : Set (Fin d → ℝ))
    (hZ : Z = {w | ∃ u ∈ X, ∃ v ∈ Λ, w = encode u v})
    (z₀ : Fin d → ℝ) (hz₀ : z₀ ∈ Z)
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (z Fhat : ℕ → Ω → Fin d → ℝ)
    (F b ξ : Fin T → Ω → Fin d → ℝ)
    (gx : Fin T → Ω → ((Fin p → ℝ) →L[ℝ] ℝ))
    (gLam : Fin T → Ω → ((Fin q → ℝ) →L[ℝ] ℝ))
    (hgx : ∀ t ω, HasFDerivAt
      (fun y => L y (lam t ω)) (gx t ω) (x t ω))
    (hgLam : ∀ t ω, HasFDerivAt
      (fun v => L (x t ω) v) (gLam t ω) (lam t ω))
    (hoperator : ∀ ω t u, u ∈ X → ∀ v, v ∈ Λ →
      gx t ω (u - x t ω) - gLam t ω (v - lam t ω) =
        dot (F t ω) (fun i => z t ω i - encode u v i))
    (hencode : ∀ (t : Fin T) ω,
      z t ω = encode (x t ω) (lam t ω))
    (hdiam : ∀ w ∈ Z, ∀ u ∈ Z,
      Real.sqrt (sqDist w u) ≤ D)
    (hne : ∀ a c, sqDist (P a) (P c) ≤ sqDist a c)
    (hupdate : ∀ ω t,
      z (t + 1) ω = P (fun i => z t ω i -
        binaryStep T D G * Fhat t ω i))
    (hfix : ∀ u ∈ Z, P u = u)
    (horacle : ∀ (t : Fin T) ω i,
      Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hbnorm : ∀ t ω, Real.sqrt (sqNorm (b t ω)) ≤
      binaryBias p β ρ (logarithmicCap ρ (T : ℝ)))
    (m : Fin T → MeasurableSpace Ω)
    (hm : ∀ t, m t ≤ m₀)
    (hsigma : ∀ t, SigmaFinite (μ.trim (hm t)))
    (hadapt : ∀ s t i, s < t → StronglyMeasurable[m t]
      (fun ω => ξ s ω i))
    (hpred : ∀ (t : Fin T) i, StronglyMeasurable[m t]
      (fun ω => z t ω i - z₀ i))
    (hξ_meas : ∀ t i,
      AEStronglyMeasurable (fun ω => ξ t ω i) μ)
    (hFhat_meas : ∀ (t : Fin T) i,
      AEStronglyMeasurable (fun ω => Fhat t ω i) μ)
    (hb_meas : ∀ t i,
      AEStronglyMeasurable (fun ω => b t ω i) μ)
    (hξ_sqint : ∀ t,
      Integrable (fun ω => sqNorm (ξ t ω)) μ)
    (hzero : ∀ t i, μ[(fun ω => ξ t ω i)|m t] =ᵐ[μ] 0)
    (hvar_cond : ∀ t,
      ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (ξ t ω))|m t] ω ≤
        noiseBudget p β)
    (hFhat_int : ∀ (t : Fin T), Integrable
      (fun ω => sqNorm (Fhat t ω)) μ)
    (hFhat_cond : ∀ t,
      ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (Fhat t ω))|m t] ω ≤ G ^ 2)
    (B : Fin T → Fin p → ℝ)
    (hB : ∀ t i, B t i ≤ Real.exp 1)
    (n : Fin T → Fin p → ℕ) :
    (∫ ω, restrictedGap X Λ L (average (fun t => x t ω))
      (average (fun t => lam t ω)) ∂μ) ≤ ε ∧
    (∑ t, ∑ i, B t i) ≤ Real.exp 1 * (p : ℝ) *
      (rateCoefficient p D G β ρ ^ 2 / ε ^ 2 + 2) ∧
    (∑ t, ∑ i,
      cappedProbeCount (logarithmicCap ρ (T : ℝ)) (n t i)) ≤
      (p : ℝ) * (rateCoefficient p D G β ρ ^ 2 / ε ^ 2 + 2) *
        ((Real.log (rateCoefficient p D G β ρ ^ 2 + 2) +
          2 * Real.log (1 / ε)) / (2 * |Real.log ρ|) + 2) := by
  have hTpos : 0 < T := by
    rw [hTdef]
    simp [accuracyIterations]
  have hη : 0 < binaryStep T D G := by
    unfold binaryStep
    have hTreal : 0 < (T : ℝ) := by exact_mod_cast hTpos
    positivity
  have hV : 0 ≤ noiseBudget p β := by
    unfold noiseBudget
    positivity
  have hclosed := ConvergenceContinuousOn.expected_restricted_gap_bound_of_fderiv
    μ hTpos X Λ L hX hΛ hXcompact hΛcompact hL hconcave hconvex
    x lam hx hlam hxmeas hlammeas encode hencode_cont Z hZ z₀ hz₀
    P z Fhat F b ξ gx gLam hgx hgLam hoperator
    (binaryStep T D G) D G
    (binaryBias p β ρ (logarithmicCap ρ (T : ℝ)))
    (noiseBudget p β) hη hD.le hV
    hencode hdiam hne hupdate hfix horacle hbnorm m hm hsigma
    hadapt hpred hξ_meas hFhat_meas hb_meas hξ_sqint hzero
    hvar_cond hFhat_int hFhat_cond
  subst T
  have hgap :
      (∫ ω, restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) ∂μ) ≤
      D ^ 2 / (2 * (D / (G * Real.sqrt
        (accuracyIterations (rateCoefficient p D G β ρ ^ 2) ε : ℝ))) *
        (accuracyIterations (rateCoefficient p D G β ρ ^ 2) ε : ℝ)) +
      (D / (G * Real.sqrt
        (accuracyIterations (rateCoefficient p D G β ρ ^ 2) ε : ℝ))) *
        G ^ 2 / 2 +
      D * Real.sqrt (noiseBudget p β /
        (accuracyIterations (rateCoefficient p D G β ρ ^ 2) ε : ℝ)) +
      D * Real.sqrt (p : ℝ) *
        (ρ ^ (logarithmicCap ρ
          (accuracyIterations (rateCoefficient p D G β ρ ^ 2) ε : ℝ) + 1) /
          (β * ((logarithmicCap ρ
            (accuracyIterations (rateCoefficient p D G β ρ ^ 2) ε : ℝ) : ℝ)
            + 1) * (1 - ρ))) := by
    simpa [binaryStep, binaryBias, mul_assoc] using hclosed
  exact accuracy_with_payload D G β ρ ε _ hD hG hβ hρ₀ hρ₁
    hε₀ hε₁ B hB n hgap

end IndirectMultipliers.BinaryClosedAccuracy
