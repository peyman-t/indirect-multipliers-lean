import IndirectMultipliers.SaddleJensen
import IndirectMultipliers.ExpectedGapBound
import IndirectMultipliers.OracleBudget
import IndirectMultipliers.PredictableDot
import IndirectMultipliers.NoiseIntegrability
import IndirectMultipliers.ConditionalOrthogonality
import IndirectMultipliers.ConditionalMoment
import IndirectMultipliers.PairMoment

/-! Assembly of the manuscript's finite-time saddle-gap comparison. -/

namespace IndirectMultipliers.ConvergenceAssembly

open MeasureTheory
open IndirectMultipliers.ProjectedRegret
open IndirectMultipliers.StochasticGap
open IndirectMultipliers.SaddleJensen

variable {E H Ω : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup H] [Module ℝ H]

theorem average_mem_of_convex {T : ℕ} (hT : 0 < T)
    (S : Set E) (hS : Convex ℝ S) (a : Fin T → E)
    (ha : ∀ t, a t ∈ S) : average a ∈ S := by
  have hweight : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      0 ≤ (1 / (T : ℝ)) := by
    intro _ _
    positivity
  have hsum : (∑ _t : Fin T, (1 / (T : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hT)
    field_simp
  exact hS.sum_mem hweight hsum (fun t _ => ha t)

/-- A bounded comparator diameter makes the finite-horizon linearized
supremum well-defined at each sample path. -/
theorem linearized_set_bddAbove_of_diameter
    {T d : ℕ} (Z : Set (Fin d → ℝ))
    (z₀ : Fin d → ℝ) (F z : Fin T → Ω → Fin d → ℝ)
    (D : ℝ)
    (hdiam : ∀ u ∈ Z,
      Real.sqrt (sqNorm (fun i => u i - z₀ i)) ≤ D)
    (ω : Ω) :
    BddAbove ((fun u : Fin d → ℝ =>
      ∑ t : Fin T, dot (F t ω) (fun i => z t ω i - u i)) '' Z) := by
  let a : Fin d → ℝ := fun i => ∑ t : Fin T, F t ω i
  refine ⟨(∑ t : Fin T,
    dot (F t ω) (fun i => z t ω i - z₀ i)) +
      D * Real.sqrt (sqNorm a), ?_⟩
  intro r hr
  rcases hr with ⟨u, hu, rfl⟩
  have hdecomp := noise_decomposition (fun t => F t ω)
    (fun t => z t ω) u z₀
  have hdot := dot_le_D_norm (fun i => -a i)
    (fun i => u i - z₀ i) D (hdiam u hu)
  have hdotneg : dot (fun i => -a i) (fun i => u i - z₀ i) =
      -dot a (fun i => u i - z₀ i) := by
    unfold dot
    simp only [neg_mul, Finset.sum_neg_distrib]
  have hsqneg : sqNorm (fun i => -a i) = sqNorm a := by
    unfold sqNorm
    simp only [Even.neg_pow (even_two)]
  rw [hdotneg, hsqneg] at hdot
  change -(∑ t : Fin T, dot (F t ω)
    (fun i => z t ω i - u i)) =
      -(∑ t : Fin T, dot (F t ω)
        (fun i => z t ω i - z₀ i)) +
        dot a (fun i => u i - z₀ i) at hdecomp
  linarith

/-- Jensen and the pointwise first-order saddle inequality provide the exact
pathwise hypothesis in `ExpectedGapBound`. The encoding identifies primal-dual
comparators with the coordinates used by the projected-regret argument. -/
theorem pair_gap_pathwise
    {T d : ℕ} (hT : 0 < T)
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (x : Fin T → Ω → E) (lam : Fin T → Ω → H)
    (encode : E → H → Fin d → ℝ)
    (Z : Set (Fin d → ℝ))
    (hZ : Z = {w | ∃ u ∈ X, ∃ v ∈ Λ, w = encode u v})
    (z₀ : Fin d → ℝ) (D : ℝ)
    (F z : Fin T → Ω → Fin d → ℝ)
    (hdiam : ∀ w ∈ Z,
      Real.sqrt (sqNorm (fun i => w i - z₀ i)) ≤ D)
    (hX : X.Nonempty) (hΛ : Λ.Nonempty)
    (hx : ∀ t ω, x t ω ∈ X)
    (hlam : ∀ t ω, lam t ω ∈ Λ)
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (hfirst : ∀ ω t u, u ∈ X → ∀ v, v ∈ Λ →
      L u (lam t ω) - L (x t ω) v ≤
        dot (F t ω) (fun i => z t ω i - encode u v i))
    (ω : Ω) :
    pairGap X Λ L (average (fun t => x t ω))
      (average (fun t => lam t ω)) ≤
      linearizedSup Z F z ω / (T : ℝ) := by
  classical
  have hTreal : 0 < (T : ℝ) := by exact_mod_cast hT
  have hweight : 0 ≤ 1 / (T : ℝ) := by positivity
  have hbounded := linearized_set_bddAbove_of_diameter Z z₀ F z D hdiam ω
  unfold pairGap
  apply csSup_le
  · rcases hX with ⟨u, hu⟩
    rcases hΛ with ⟨v, hv⟩
    exact ⟨_, ⟨u, hu, v, hv, rfl⟩⟩
  · intro r hr
    rcases hr with ⟨u, hu, v, hv, rfl⟩
    have hjensen := saddle_difference_average_le hT X Λ L
      (fun t => x t ω) (fun t => lam t ω)
      (fun t => hx t ω) (fun t => hlam t ω)
      hconcave hconvex u hu v hv
    have hsum :
        (∑ t : Fin T, (1 / (T : ℝ)) *
          (L u (lam t ω) - L (x t ω) v)) ≤
        (∑ t : Fin T, (1 / (T : ℝ)) *
          dot (F t ω) (fun i => z t ω i - encode u v i)) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hfirst ω t u hu v hv) hweight
    have hmem : encode u v ∈ Z := by
      rw [hZ]
      exact ⟨u, hu, v, hv, rfl⟩
    have hle : (∑ t : Fin T,
        dot (F t ω) (fun i => z t ω i - encode u v i)) ≤
        linearizedSup Z F z ω := by
      exact le_csSup hbounded ⟨encode u v, hmem, rfl⟩
    calc
      L u (average (fun t => lam t ω)) -
          L (average (fun t => x t ω)) v ≤
        ∑ t : Fin T, (1 / (T : ℝ)) *
          (L u (lam t ω) - L (x t ω) v) := hjensen
      _ ≤ ∑ t : Fin T, (1 / (T : ℝ)) *
          dot (F t ω) (fun i => z t ω i - encode u v i) := hsum
      _ = (∑ t : Fin T,
          dot (F t ω) (fun i => z t ω i - encode u v i)) / (T : ℝ) := by
        rw [← Finset.mul_sum]
        ring
      _ ≤ linearizedSup Z F z ω / (T : ℝ) :=
        div_le_div_of_nonneg_right hle hTreal.le

/- Attainment of the primal maximum and dual minimum identifies the pairwise
gap with the manuscript's max-minus-min restricted gap. -/
omit [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H] in
theorem restricted_gap_eq_pair_gap_of_extrema
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (xbar : Ω → E) (lambar : Ω → H)
    (umax : Ω → E) (vmin : Ω → H)
    (humax : ∀ ω, umax ω ∈ X)
    (hmax : ∀ ω u, u ∈ X → L u (lambar ω) ≤ L (umax ω) (lambar ω))
    (hvmin : ∀ ω, vmin ω ∈ Λ)
    (hmin : ∀ ω v, v ∈ Λ → L (xbar ω) (vmin ω) ≤ L (xbar ω) v) :
    ∀ ω, restrictedGap X Λ L (xbar ω) (lambar ω) =
      pairGap X Λ L (xbar ω) (lambar ω) := by
  intro ω
  exact (pair_gap_eq_restricted_gap_of_extrema X Λ L
    (xbar ω) (lambar ω) (umax ω) (humax ω)
    (hmax ω) (vmin ω) (hvmin ω) (hmin ω)).symm

/-- The projected updates, conditional oracle moments, and saddle comparison
imply the manuscript's max-minus-min expected-gap constant. -/
theorem expected_restricted_gap_bound
    [TopologicalSpace E] [TopologicalSpace H]
    [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T d : ℕ} (hT : 0 < T)
    (X : Set E) (Λ : Set H) (L : E → H → ℝ)
    (x : Fin T → Ω → E) (lam : Fin T → Ω → H)
    (encode : E → H → Fin d → ℝ)
    (Z : Set (Fin d → ℝ))
    (hZ : Z = {w | ∃ u ∈ X, ∃ v ∈ Λ, w = encode u v})
    (z₀ : Fin d → ℝ) (hz₀ : z₀ ∈ Z)
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (z Fhat : ℕ → Ω → Fin d → ℝ)
    (F b ξ : Fin T → Ω → Fin d → ℝ)
    (η D G bias V : ℝ)
    (hη : 0 < η) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hX : X.Nonempty) (hΛ : Λ.Nonempty)
    (hx : ∀ t ω, x t ω ∈ X)
    (hlam : ∀ t ω, lam t ω ∈ Λ)
    (hconcave : ∀ v ∈ Λ, ConcaveOn ℝ X (fun y => L y v))
    (hconvex : ∀ u ∈ X, ConvexOn ℝ Λ (fun v => L u v))
    (hXcompact : IsCompact X) (hΛcompact : IsCompact Λ)
    (hLprimal_cont : ∀ ω, ContinuousOn
      (fun u => L u (average (fun t => lam t ω))) X)
    (hLdual_cont : ∀ ω, ContinuousOn
      (fun v => L (average (fun t => x t ω)) v) Λ)
    (hfirst : ∀ ω t u, u ∈ X → ∀ v, v ∈ Λ →
      L u (lam t ω) - L (x t ω) v ≤
        dot (F t ω) (fun i => z t ω i - encode u v i))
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
      ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (Fhat t ω))|m t] ω ≤ G ^ 2)
    (hsup_meas : AEStronglyMeasurable
      (linearizedSup Z F (fun t ω => z t ω)) μ)
    (hgap_meas : AEStronglyMeasurable (fun ω =>
      restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω))) μ) :
    (∫ ω, restrictedGap X Λ L (average (fun t => x t ω))
      (average (fun t => lam t ω)) ∂μ) ≤
      D ^ 2 / (2 * η * (T : ℝ)) + η * G ^ 2 / 2 +
        D * Real.sqrt (V / (T : ℝ)) + D * bias := by
  classical
  have hmax_exists (ω : Ω) : ∃ u ∈ X, ∀ w ∈ X,
      L w (average (fun t => lam t ω)) ≤
        L u (average (fun t => lam t ω)) := by
    rcases hXcompact.exists_isMaxOn hX (hLprimal_cont ω) with
      ⟨u, hu, hmax⟩
    exact ⟨u, hu, hmax⟩
  choose umax humax hmax using hmax_exists
  have hmin_exists (ω : Ω) : ∃ v ∈ Λ, ∀ w ∈ Λ,
      L (average (fun t => x t ω)) v ≤
        L (average (fun t => x t ω)) w := by
    rcases hΛcompact.exists_isMinOn hΛ (hLdual_cont ω) with
      ⟨v, hv, hmin⟩
    exact ⟨v, hv, hmin⟩
  choose vmin hvmin hmin using hmin_exists
  have hZne : Z.Nonempty := by
    rcases hX with ⟨u, hu⟩
    rcases hΛ with ⟨v, hv⟩
    rw [hZ]
    exact ⟨encode u v, u, hu, v, hv, rfl⟩
  have hzmem : ∀ (t : Fin T) ω, z t ω ∈ Z := by
    intro t ω
    rw [hencode t ω, hZ]
    exact ⟨x t ω, hx t ω, lam t ω, hlam t ω, rfl⟩
  have hdiam₀ : ∀ u ∈ Z,
      Real.sqrt (sqNorm (fun i => u i - z₀ i)) ≤ D := by
    intro u hu
    exact hdiam u hu z₀ hz₀
  have hinit : ∀ ω u, u ∈ Z → sqDist (z 0 ω) u ≤ D ^ 2 := by
    intro ω u hu
    have hroot := hdiam (z 0 ω) (hzmem ⟨0, hT⟩ ω) u hu
    have hsquare := Real.sq_sqrt (sqDist_nonneg (z 0 ω) u)
    nlinarith [Real.sqrt_nonneg (sqDist (z 0 ω) u)]
  have hiter : ∀ ω (t : Fin T) u, u ∈ Z →
      Real.sqrt (sqDist (z t ω) u) ≤ D := by
    intro ω t u hu
    exact hdiam (z t ω) (hzmem t ω) u hu
  let C : Ω → ℝ :=
    IndirectMultipliers.OracleBudget.regretBudget D η
      (fun (t : Fin T) (ω : Ω) => Fhat t ω)
  have hregret : ∀ ω u, u ∈ Z →
      (∑ t : Fin T, dot (Fhat t ω)
        (fun i => z t ω i - u i)) ≤ C ω := by
    intro ω u hu
    exact projected_regret_fin P z Fhat Z η D hη hne hupdate hfix
      hinit ω u hu
  have hbias : ∀ ω u, u ∈ Z →
      -(∑ t : Fin T, dot (b t ω) (fun i => z t ω i - u i)) ≤
        (T : ℝ) * D * bias :=
    pointwise_bias_sum b (fun t ω => z t ω) Z D bias hbnorm
      (fun ω t u hu => hiter ω t u hu)
  have hcoord :=
    IndirectMultipliers.PairMoment.noise_coordinate_moments_of_sqnorm
      μ ξ hξ_meas hξ_sqint
  have hξ : ∀ t i, Integrable (fun ω => ξ t ω i) μ := by
    intro t i
    exact (hcoord.1 t i).integrable one_le_two
  have hFhat_lp :=
    IndirectMultipliers.PairMoment.noise_coordinate_moments_of_sqnorm
      μ (fun (t : Fin T) (ω : Ω) => Fhat t ω)
      hFhat_meas hFhat_int
  have hFhat_coord : ∀ (t : Fin T) i,
      Integrable (fun ω => Fhat t ω i) μ := by
    intro t i
    exact (hFhat_lp.1 t i).integrable one_le_two
  have hb_coord : ∀ t i, Integrable (fun ω => b t ω i) μ := by
    intro t i
    apply Integrable.mono' (integrable_const bias) (hb_meas t i)
    filter_upwards [] with ω
    have hsingle : (b t ω i) ^ 2 ≤ sqNorm (b t ω) := by
      unfold sqNorm
      exact Finset.single_le_sum
        (fun j _ => sq_nonneg (b t ω j)) (Finset.mem_univ i)
    have hroot := Real.sqrt_le_sqrt hsingle
    have hcoordbound : ‖b t ω i‖ ≤ bias := by
      simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
        hroot.trans (hbnorm t ω)
    exact hcoordbound
  have hFcoord : ∀ t i, Integrable (fun ω => F t ω i) μ := by
    intro t i
    have heq : (fun ω => F t ω i) =
        (fun ω => Fhat t ω i - b t ω i - ξ t ω i) := by
      funext ω
      rw [horacle t ω i]
      ring
    rw [heq]
    exact ((hFhat_coord t i).sub (hb_coord t i)).sub (hξ t i)
  have hpred_bound : ∀ (t : Fin T) i ω,
      ‖z t ω i - z₀ i‖ ≤ D := by
    intro t i ω
    have hsingle : (z t ω i - z₀ i) ^ 2 ≤
        sqDist (z t ω) z₀ := by
      unfold sqDist sqNorm
      exact Finset.single_le_sum
        (fun j _ => sq_nonneg (z t ω j - z₀ j)) (Finset.mem_univ i)
    have hroot := Real.sqrt_le_sqrt hsingle
    have hDroot := hdiam (z t ω) (hzmem t ω) z₀ hz₀
    simpa only [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      hroot.trans hDroot
  have hprod : ∀ (t : Fin T) i, Integrable
      (fun ω => (z t ω i - z₀ i) * ξ t ω i) μ := by
    intro t i
    apply (hξ t i).bdd_mul'
      ((hpred t i).mono (hm t)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => hpred_bound t i ω)
  have hbaseline_int : Integrable (fun ω =>
      ∑ t : Fin T, dot (F t ω) (fun i => z t ω i - z₀ i)) μ := by
    have hterm (t : Fin T) (i : Fin d) : Integrable
        (fun ω => F t ω i * (z t ω i - z₀ i)) μ := by
      have h := (hFcoord t i).bdd_mul'
        ((hpred t i).mono (hm t)).aestronglyMeasurable
        (Filter.Eventually.of_forall (fun ω => hpred_bound t i ω))
      simpa only [mul_comm] using h
    exact integrable_finset_sum _ (fun t _ =>
      integrable_finset_sum _ (fun i _ => hterm t i))
  have hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ := hcoord.2
  have hvar : ∀ t, (∫ ω, sqNorm (ξ t ω) ∂μ) ≤ V := by
    intro t
    letI : SigmaFinite (μ.trim (hm t)) := hsigma t
    exact IndirectMultipliers.ConditionalMoment.integral_le_of_conditional_expectation_le
      μ (m t) (hm t) (fun ω => sqNorm (ξ t ω)) (hξ_sqint t) V
      (hvar_cond t)
  have hFhat_moment : ∀ (t : Fin T),
      (∫ ω, sqNorm (Fhat t ω) ∂μ) ≤ G ^ 2 := by
    intro t
    letI : SigmaFinite (μ.trim (hm t)) := hsigma t
    exact IndirectMultipliers.ConditionalMoment.integral_le_of_conditional_expectation_le
      μ (m t) (hm t) (fun ω => sqNorm (Fhat t ω))
      (hFhat_int t) (G ^ 2) (hFhat_cond t)
  have hbudget :=
    IndirectMultipliers.OracleBudget.regret_budget_integrable_and_mean
      μ D η G hη (fun t ω => Fhat t ω) hFhat_int hFhat_moment
  have horth :=
    IndirectMultipliers.ConditionalOrthogonality.finite_noise_pairwise_orthogonal
      μ m hm hsigma ξ hadapt hξ hpair hzero
  have hq_int :=
    IndirectMultipliers.NoiseIntegrability.summed_noise_sqnorm_integrable
      μ ξ hpair
  have hsqrt_int :=
    IndirectMultipliers.NoiseIntegrability.summed_noise_norm_integrable
      μ ξ hpair
  have hpred_pair :=
    IndirectMultipliers.PredictableDot.predictable_dot_sum_integrable_and_zero
      μ m hm hsigma (fun t ω => z t ω) ξ z₀
      hpred hξ hprod hzero
  have hsup_int : Integrable
      (linearizedSup Z F (fun t ω => z t ω)) μ := by
    let B : Ω → ℝ := fun ω =>
      ∑ t : Fin T, dot (F t ω) (fun i => z t ω i - z₀ i)
    let U : Ω → ℝ := fun ω =>
      C ω + (T : ℝ) * D * bias -
        (∑ t : Fin T, dot (ξ t ω) (fun i => z t ω i - z₀ i)) +
        D * Real.sqrt (sqNorm (fun i => ∑ t : Fin T, ξ t ω i))
    have hU_int : Integrable U μ :=
      ((hbudget.1.add (integrable_const _)).sub hpred_pair.1).add
        (hsqrt_int.const_mul D)
    have hB_le (ω : Ω) : B ω ≤
        linearizedSup Z F (fun t ω => z t ω) ω := by
      have hbdd := linearized_set_bddAbove_of_diameter Z z₀ F
        (fun t ω => z t ω) D hdiam₀ ω
      exact le_csSup hbdd ⟨z₀, hz₀, rfl⟩
    have hsup_le (ω : Ω) :
        linearizedSup Z F (fun t ω => z t ω) ω ≤ U ω :=
      linearized_sup_pathwise Z hZne z₀ F
        (fun t ω => Fhat t ω) b ξ (fun t ω => z t ω)
        C D bias horacle hregret hbias hdiam₀ ω
    have hbound_int : Integrable (fun ω => |B ω| + |U ω|) μ :=
      hbaseline_int.abs.add hU_int.abs
    apply Integrable.mono' hbound_int hsup_meas
    filter_upwards [] with ω
    have hlow := hB_le ω
    have hhigh := hsup_le ω
    have habs : |linearizedSup Z F (fun t ω => z t ω) ω| ≤
        |B ω| + |U ω| := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (B ω), abs_nonneg (U ω)]
      · linarith [le_abs_self (U ω), abs_nonneg (B ω)]
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (abs_nonneg (B ω)) (abs_nonneg (U ω)))]
      using habs
  have hgap_path : ∀ ω,
      pairGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) ≤
        linearizedSup Z F (fun t ω => z t ω) ω / (T : ℝ) := by
    intro ω
    exact pair_gap_pathwise hT X Λ L x lam encode Z hZ z₀ D
      F (fun t ω => z t ω) hdiam₀ hX hΛ hx hlam
      hconcave hconvex hfirst ω
  have hgap_eq : ∀ ω,
      restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) =
      pairGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) :=
    restricted_gap_eq_pair_gap_of_extrema X Λ L
      (fun ω => average (fun t => x t ω))
      (fun ω => average (fun t => lam t ω))
      umax vmin humax hmax hvmin hmin
  have hXconvex : Convex ℝ X := by
    rcases hΛ with ⟨v, hv⟩
    exact (hconcave v hv).1
  have hΛconvex : Convex ℝ Λ := by
    rcases hX with ⟨u, hu⟩
    exact (hconvex u hu).1
  have havgX (ω : Ω) : average (fun t => x t ω) ∈ X :=
    average_mem_of_convex hT X hXconvex _ (fun t => hx t ω)
  have havgΛ (ω : Ω) : average (fun t => lam t ω) ∈ Λ :=
    average_mem_of_convex hT Λ hΛconvex _ (fun t => hlam t ω)
  have hgap_nonneg (ω : Ω) :
      0 ≤ restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) := by
    let xb := average (fun t => x t ω)
    let lb := average (fun t => lam t ω)
    have hsup : L xb lb ≤ sSup {r : ℝ | ∃ u ∈ X, r = L u lb} := by
      apply le_csSup
      · refine ⟨L (umax ω) lb, ?_⟩
        rintro r ⟨u, hu, rfl⟩
        exact hmax ω u hu
      · exact ⟨xb, havgX ω, rfl⟩
    have hinf : sInf {r : ℝ | ∃ v ∈ Λ, r = L xb v} ≤ L xb lb := by
      apply csInf_le
      · refine ⟨L xb (vmin ω), ?_⟩
        rintro r ⟨v, hv, rfl⟩
        exact hmin ω v hv
      · exact ⟨lb, havgΛ ω, rfl⟩
    change 0 ≤ sSup {r : ℝ | ∃ u ∈ X, r = L u lb} -
      sInf {r : ℝ | ∃ v ∈ Λ, r = L xb v}
    linarith
  have hgap_int : Integrable (fun ω =>
      restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω))) μ := by
    have hupper_int : Integrable (fun ω =>
        linearizedSup Z F (fun t ω => z t ω) ω / (T : ℝ)) μ :=
      hsup_int.div_const _
    apply Integrable.mono' hupper_int hgap_meas
    filter_upwards [] with ω
    have hnonneg := hgap_nonneg ω
    have hle : restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) ≤
        linearizedSup Z F (fun t ω => z t ω) ω / (T : ℝ) := by
      rw [hgap_eq ω]
      exact hgap_path ω
    have hupper_nonneg : 0 ≤
        linearizedSup Z F (fun t ω => z t ω) ω / (T : ℝ) :=
      hnonneg.trans hle
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg hupper_nonneg] using hle
  have hpair_int : Integrable (fun ω =>
      pairGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω))) μ := by
    convert hgap_int using 1
    funext ω
    exact (hgap_eq ω).symm
  have hpair_expected := IndirectMultipliers.ExpectedGapBound.expected_gap_bound
    μ hT Z hZne z₀ F (fun t ω => Fhat t ω) b ξ
    (fun t ω => z t ω) C
    (fun ω => pairGap X Λ L (average (fun t => x t ω))
      (average (fun t => lam t ω))) η D G bias V
    hη hD hV horacle hregret hbias hdiam₀ hpair horth hvar
    hq_int hsqrt_int hsup_int hbudget.1 hbudget.2
    hpred_pair.1 hpred_pair.2 hpair_int hgap_path
  calc
    (∫ ω, restrictedGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) ∂μ) =
      (∫ ω, pairGap X Λ L (average (fun t => x t ω))
        (average (fun t => lam t ω)) ∂μ) :=
      integral_congr_ae (Filter.Eventually.of_forall hgap_eq)
    _ ≤ _ := hpair_expected

end IndirectMultipliers.ConvergenceAssembly
