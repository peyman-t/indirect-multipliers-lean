import IndirectMultipliers.ConvergenceAssembly
import IndirectMultipliers.ConvergenceMeasurability
import IndirectMultipliers.SaddleDirectional
import IndirectMultipliers.RestrictedGapContinuousOn
import Mathlib.Analysis.Convex.Combination

/-! Finite-dimensional convergence bound requiring joint continuity of the
Lagrangian only on the compact comparator product. -/

namespace IndirectMultipliers.ConvergenceContinuousOn

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.SaddleJensen
open IndirectMultipliers.StochasticGap

private theorem average_mem_convex
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ℕ} (hT : 0 < T)
    (X : Set E) (hX : Convex ℝ X)
    (x : Fin T → E) (hx : ∀ t, x t ∈ X) :
    average x ∈ X := by
  have hweight : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      0 ≤ (1 / (T : ℝ)) := by
    intro _ _
    exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hsum : (∑ _t : Fin T, (1 / (T : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
    field_simp
  exact hX.sum_mem hweight hsum (fun t _ => hx t)

/-- The manuscript's finite-time restricted saddle-gap bound for compact
finite-dimensional primal and dual sets. The operator identity connects the
Fréchet derivatives of the Lagrangian to the encoded projected-update vector.
Conditional moment bounds use integrable squared norms, as required for the
conditional expectations to represent the manuscript's moments. -/
theorem expected_restricted_gap_bound_of_fderiv
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T p q d : ℕ} (hT : 0 < T)
    (X : Set (Fin p → ℝ)) (Λ : Set (Fin q → ℝ))
    (L : (Fin p → ℝ) → (Fin q → ℝ) → ℝ)
    (hX : X.Nonempty) (hΛ : Λ.Nonempty)
    (hXcompact : IsCompact X) (hΛcompact : IsCompact Λ)
    (hL : ContinuousOn
      (fun a : (Fin p → ℝ) × (Fin q → ℝ) => L a.1 a.2)
      (X ×ˢ Λ))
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
    (η D G bias V : ℝ)
    (hη : 0 < η) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hencode : ∀ (t : Fin T) ω,
      z t ω = encode (x t ω) (lam t ω))
    (hdiam : ∀ w ∈ Z, ∀ u ∈ Z,
      Real.sqrt (sqDist w u) ≤ D)
    (hne : ∀ a c, sqDist (P a) (P c) ≤ sqDist a c)
    (hupdate : ∀ ω t,
      z (t + 1) ω = P (fun i => z t ω i - η * Fhat t ω i))
    (hfix : ∀ u ∈ Z, P u = u)
    (horacle : ∀ (t : Fin T) ω i,
      Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hbnorm : ∀ t ω, Real.sqrt (sqNorm (b t ω)) ≤ bias)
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
      ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (ξ t ω))|m t] ω ≤ V)
    (hFhat_int : ∀ (t : Fin T), Integrable
      (fun ω => sqNorm (Fhat t ω)) μ)
    (hFhat_cond : ∀ t,
      ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (Fhat t ω))|m t] ω ≤ G ^ 2) :
    (∫ ω, restrictedGap X Λ L (average (fun t => x t ω))
      (average (fun t => lam t ω)) ∂μ) ≤
      D ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 +
        D * Real.sqrt (V / (T : ℝ)) + D * bias := by
  have hXconvex : Convex ℝ X := by
    rcases hΛ with ⟨v, hv⟩
    exact (hconcave v hv).1
  have hΛconvex : Convex ℝ Λ := by
    rcases hX with ⟨u, hu⟩
    exact (hconvex u hu).1
  have hfirst : ∀ ω t u, u ∈ X → ∀ v, v ∈ Λ →
      L u (lam t ω) - L (x t ω) v ≤
        dot (F t ω) (fun i => z t ω i - encode u v i) := by
    intro ω t u hu v hv
    exact IndirectMultipliers.SaddleDirectional.saddle_first_order_dot_of_fderiv
      X Λ L hXconvex hΛconvex hconcave hconvex
      (x t ω) u (hx t ω) hu (lam t ω) v (hlam t ω) hv
      (gx t ω) (gLam t ω) (hgx t ω) (hgLam t ω)
      (F t ω) (z t ω) encode (hoperator ω t u hu v hv)
  have hXavg (ω : Ω) : average (fun t => x t ω) ∈ X :=
    average_mem_convex hT X hXconvex (fun t => x t ω)
      (fun t => hx t ω)
  have hΛavg (ω : Ω) : average (fun t => lam t ω) ∈ Λ :=
    average_mem_convex hT Λ hΛconvex (fun t => lam t ω)
      (fun t => hlam t ω)
  have hcontX (ω : Ω) : ContinuousOn
      (fun u => L u (average (fun t => lam t ω))) X := by
    have hmap : Continuous
        (fun u : Fin p → ℝ => (u, average (fun t => lam t ω))) :=
      continuous_id.prodMk continuous_const
    have hmem : ∀ u ∈ X,
        (u, average (fun t => lam t ω)) ∈ X ×ˢ Λ :=
      fun u hu => ⟨hu, hΛavg ω⟩
    simpa [Function.comp_def] using hL.comp hmap.continuousOn hmem
  have hcontΛ (ω : Ω) : ContinuousOn
      (fun v => L (average (fun t => x t ω)) v) Λ := by
    have hmap : Continuous
        (fun v : Fin q → ℝ => (average (fun t => x t ω), v)) :=
      continuous_const.prodMk continuous_id
    have hmem : ∀ v ∈ Λ,
        (average (fun t => x t ω), v) ∈ X ×ˢ Λ :=
      fun v hv => ⟨hXavg ω, hv⟩
    simpa [Function.comp_def] using hL.comp hmap.continuousOn hmem
  have hlin :=
    IndirectMultipliers.LinearizedSupMeasurability.encoded_linearizedSup_aestronglyMeasurable
      μ X Λ hXcompact hΛcompact encode hencode_cont Z hZ z₀ m hm
      F (fun (t : Fin T) (ω : Ω) => Fhat t ω) b ξ
      (fun (t : Fin T) (ω : Ω) => z t ω)
      horacle hFhat_meas hb_meas hξ_meas hpred
  have hgap : AEStronglyMeasurable
      (fun ω => restrictedGap X Λ L
        (average (fun t => x t ω)) (average (fun t => lam t ω))) μ :=
    (IndirectMultipliers.RestrictedGapContinuousOn.restrictedGap_measurable_fin_average_of_continuousOn
      X Λ L hXcompact hΛcompact hL x lam hxmeas hlammeas
      hXavg hΛavg).aestronglyMeasurable
  exact IndirectMultipliers.ConvergenceAssembly.expected_restricted_gap_bound
    μ hT X Λ L x lam encode Z hZ z₀ hz₀ P z Fhat F b ξ
    η D G bias V hη hD hV hX hΛ hx hlam hconcave hconvex
    hXcompact hΛcompact hcontX hcontΛ hfirst hencode
    hdiam hne hupdate hfix horacle hbnorm m hm hsigma hadapt hpred
    hξ_meas hFhat_meas hb_meas hξ_sqint hzero hvar_cond
    hFhat_int hFhat_cond hlin hgap

end IndirectMultipliers.ConvergenceContinuousOn
