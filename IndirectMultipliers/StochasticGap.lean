import IndirectMultipliers.ProjectedRegret
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite-horizon stochastic lemmas used by the saddle-gap proof.  The noise
second-moment statement assumes pairwise orthogonality, the consequence of
the manuscript's conditional martingale-difference hypothesis used here.
-/

namespace IndirectMultipliers.StochasticGap

open scoped BigOperators
open MeasureTheory
open IndirectMultipliers.ProjectedRegret

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem scalar_noise_second_moment_eq
    {T : ℕ} (ξ : Fin T → Ω → ℝ)
    (hpair : ∀ s t, Integrable (fun ω => ξ s ω * ξ t ω) μ)
    (horth : ∀ s t, s ≠ t → (∫ ω, ξ s ω * ξ t ω ∂μ) = 0) :
    (∫ ω, (∑ t : Fin T, ξ t ω) ^ 2 ∂μ) =
      ∑ t : Fin T, (∫ ω, (ξ t ω) ^ 2 ∂μ) := by
  classical
  have hexpand (ω : Ω) :
      (∑ t : Fin T, ξ t ω) ^ 2 =
        ∑ s : Fin T, ∑ t : Fin T, ξ s ω * ξ t ω := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
  have hint (s : Fin T) :
      Integrable (fun ω => ∑ t : Fin T, ξ s ω * ξ t ω) μ :=
    integrable_finset_sum _ (fun t _ => hpair s t)
  calc
    (∫ ω, (∑ t : Fin T, ξ t ω) ^ 2 ∂μ) =
        ∫ ω, ∑ s : Fin T, ∑ t : Fin T, ξ s ω * ξ t ω ∂μ := by
          congr 1
          funext ω
          exact hexpand ω
    _ = ∑ s : Fin T, ∑ t : Fin T,
          (∫ ω, ξ s ω * ξ t ω ∂μ) := by
          rw [integral_finset_sum _ (fun s _ => hint s)]
          apply Finset.sum_congr rfl
          intro s _
          rw [integral_finset_sum _ (fun t _ => hpair s t)]
    _ = ∑ s : Fin T, (∫ ω, (ξ s ω) ^ 2 ∂μ) := by
          apply Finset.sum_congr rfl
          intro s _
          calc
            (∑ t : Fin T, ∫ ω, ξ s ω * ξ t ω ∂μ) =
                ∑ t : Fin T, if s = t then (∫ ω, (ξ s ω) ^ 2 ∂μ) else 0 := by
                  apply Finset.sum_congr rfl
                  intro t _
                  by_cases h : s = t
                  · subst t
                    simp [pow_two]
                  · simp [h, horth s t h]
            _ = ∫ ω, (ξ s ω) ^ 2 ∂μ := by simp

theorem scalar_noise_second_moment
    {T : ℕ} (ξ : Fin T → Ω → ℝ) (V : ℝ)
    (hpair : ∀ s t, Integrable (fun ω => ξ s ω * ξ t ω) μ)
    (horth : ∀ s t, s ≠ t → (∫ ω, ξ s ω * ξ t ω ∂μ) = 0)
    (hvar : ∀ t, (∫ ω, (ξ t ω) ^ 2 ∂μ) ≤ V) :
    (∫ ω, (∑ t : Fin T, ξ t ω) ^ 2 ∂μ) ≤ (T : ℝ) * V := by
  rw [scalar_noise_second_moment_eq μ ξ hpair horth]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hvar t))

theorem vector_noise_second_moment_eq
    {T d : ℕ} (ξ : Fin T → Ω → Fin d → ℝ)
    (hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ)
    (horth : ∀ s t i, s ≠ t →
      (∫ ω, ξ s ω i * ξ t ω i ∂μ) = 0) :
    (∫ ω, sqNorm (fun i => ∑ t : Fin T, ξ t ω i) ∂μ) =
      ∑ t : Fin T, (∫ ω, sqNorm (ξ t ω) ∂μ) := by
  classical
  have hdiag (t : Fin T) (i : Fin d) :
      Integrable (fun ω => (ξ t ω i) ^ 2) μ := by
    simpa only [pow_two] using hpair t t i
  have hsumSq (i : Fin d) :
      Integrable (fun ω => (∑ t : Fin T, ξ t ω i) ^ 2) μ := by
    have h : Integrable
        (fun ω => ∑ s : Fin T, ∑ t : Fin T,
          ξ s ω i * ξ t ω i) μ :=
      integrable_finset_sum _ (fun s _ =>
        integrable_finset_sum _ (fun t _ => hpair s t i))
    convert h using 1
    funext ω
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
  calc
    (∫ ω, sqNorm (fun i => ∑ t : Fin T, ξ t ω i) ∂μ) =
        ∑ i : Fin d, (∫ ω, (∑ t : Fin T, ξ t ω i) ^ 2 ∂μ) := by
          unfold sqNorm
          rw [integral_finset_sum _ (fun i _ => hsumSq i)]
    _ = ∑ i : Fin d, ∑ t : Fin T,
          (∫ ω, (ξ t ω i) ^ 2 ∂μ) := by
          apply Finset.sum_congr rfl
          intro i _
          exact scalar_noise_second_moment_eq μ (fun t ω => ξ t ω i)
            (fun s t => hpair s t i) (fun s t h => horth s t i h)
    _ = ∑ t : Fin T, ∑ i : Fin d,
          (∫ ω, (ξ t ω i) ^ 2 ∂μ) := Finset.sum_comm
    _ = ∑ t : Fin T, (∫ ω, sqNorm (ξ t ω) ∂μ) := by
          apply Finset.sum_congr rfl
          intro t _
          unfold sqNorm
          rw [integral_finset_sum _ (fun i _ => hdiag t i)]

theorem vector_noise_second_moment
    {T d : ℕ} (ξ : Fin T → Ω → Fin d → ℝ) (V : ℝ)
    (hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ)
    (horth : ∀ s t i, s ≠ t →
      (∫ ω, ξ s ω i * ξ t ω i ∂μ) = 0)
    (hvar : ∀ t, (∫ ω, sqNorm (ξ t ω) ∂μ) ≤ V) :
    (∫ ω, sqNorm (fun i => ∑ t : Fin T, ξ t ω i) ∂μ) ≤
      (T : ℝ) * V := by
  rw [vector_noise_second_moment_eq μ ξ hpair horth]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hvar t))

theorem integral_sq_le [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Integrable f μ)
    (hfsq : Integrable (fun ω => (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  let m : ℝ := ∫ ω, f ω ∂μ
  have hleft : Integrable (fun ω => 2 * m * f ω - m ^ 2) μ :=
    (hf.const_mul (2 * m)).sub (integrable_const _)
  have hpoint (ω : Ω) : 2 * m * f ω - m ^ 2 ≤ (f ω) ^ 2 := by
    nlinarith [sq_nonneg (f ω - m)]
  have hmono := integral_mono_ae hleft hfsq
    (Filter.Eventually.of_forall hpoint)
  have heq : (∫ ω, 2 * m * f ω - m ^ 2 ∂μ) = m ^ 2 := by
    rw [integral_sub (hf.const_mul _) (integrable_const _),
      integral_const_mul, integral_const]
    dsimp [m]
    simp only [measureReal_univ_eq_one, mul_one]
    ring
  simpa only [m, heq] using hmono

theorem integral_sqrt_le_sqrt_integral [IsProbabilityMeasure μ]
    (q : Ω → ℝ) (hq_nonneg : ∀ ω, 0 ≤ q ω)
    (hq_int : Integrable q μ)
    (hsqrt_int : Integrable (fun ω => Real.sqrt (q ω)) μ) :
    (∫ ω, Real.sqrt (q ω) ∂μ) ≤
      Real.sqrt (∫ ω, q ω ∂μ) := by
  have hsqrt_sq : Integrable
      (fun ω => (Real.sqrt (q ω)) ^ 2) μ := by
    convert hq_int using 1
    funext ω
    exact Real.sq_sqrt (hq_nonneg ω)
  have hsquare := integral_sq_le μ (fun ω => Real.sqrt (q ω))
    hsqrt_int hsqrt_sq
  have hmean : 0 ≤ ∫ ω, Real.sqrt (q ω) ∂μ :=
    integral_nonneg (fun ω => Real.sqrt_nonneg _)
  have hqmean : 0 ≤ ∫ ω, q ω ∂μ :=
    integral_nonneg hq_nonneg
  have hsquare' : (∫ ω, Real.sqrt (q ω) ∂μ) ^ 2 ≤
      ∫ ω, q ω ∂μ := by
    simpa only [Real.sq_sqrt (hq_nonneg _)] using hsquare
  nlinarith [Real.sq_sqrt hqmean, Real.sqrt_nonneg (∫ ω, q ω ∂μ)]

theorem expected_vector_noise_norm [IsProbabilityMeasure μ]
    {T d : ℕ} (ξ : Fin T → Ω → Fin d → ℝ) (V : ℝ)
    (hpair : ∀ s t i,
      Integrable (fun ω => ξ s ω i * ξ t ω i) μ)
    (horth : ∀ s t i, s ≠ t →
      (∫ ω, ξ s ω i * ξ t ω i ∂μ) = 0)
    (hvar : ∀ t, (∫ ω, sqNorm (ξ t ω) ∂μ) ≤ V)
    (hq_int : Integrable
      (fun ω => sqNorm (fun i => ∑ t : Fin T, ξ t ω i)) μ)
    (hsqrt_int : Integrable
      (fun ω => Real.sqrt (sqNorm (fun i => ∑ t : Fin T, ξ t ω i))) μ) :
    (∫ ω, Real.sqrt (sqNorm (fun i => ∑ t : Fin T, ξ t ω i)) ∂μ) ≤
      Real.sqrt ((T : ℝ) * V) := by
  have hjensen := integral_sqrt_le_sqrt_integral μ
    (fun ω => sqNorm (fun i => ∑ t : Fin T, ξ t ω i))
    (fun ω => sqNorm_nonneg _) hq_int hsqrt_int
  exact hjensen.trans (Real.sqrt_le_sqrt
    (vector_noise_second_moment μ ξ V hpair horth hvar))

theorem dot_sq_le_sqNorm_mul_sqNorm {d : ℕ}
    (a b : Fin d → ℝ) :
    (dot a b) ^ 2 ≤ sqNorm a * sqNorm b := by
  simpa only [dot, sqNorm] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a b)

theorem dot_le_norm_mul_norm {d : ℕ}
    (a b : Fin d → ℝ) :
    dot a b ≤ Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b) := by
  have hcs := dot_sq_le_sqNorm_mul_sqNorm a b
  have ha := sqNorm_nonneg a
  have hb := sqNorm_nonneg b
  have hra := Real.sq_sqrt ha
  have hrb := Real.sq_sqrt hb
  have hras := Real.sqrt_nonneg (sqNorm a)
  have hrbs := Real.sqrt_nonneg (sqNorm b)
  have hprod : (Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b)) ^ 2 =
      sqNorm a * sqNorm b := by
    rw [mul_pow, hra, hrb]
  by_contra! h
  have hy : 0 ≤ Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b) :=
    mul_nonneg hras hrbs
  have hx : 0 < dot a b := lt_of_le_of_lt hy h
  have hp : 0 <
      (dot a b - Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b)) *
      (dot a b + Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b)) :=
    mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hx hy)
  nlinarith

theorem dot_le_D_norm {d : ℕ}
    (a b : Fin d → ℝ) (D : ℝ)
    (hb : Real.sqrt (sqNorm b) ≤ D) :
    dot a b ≤ D * Real.sqrt (sqNorm a) := by
  have h := dot_le_norm_mul_norm a b
  have hmul : Real.sqrt (sqNorm a) * Real.sqrt (sqNorm b) ≤
      Real.sqrt (sqNorm a) * D :=
    mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (sqNorm a))
  nlinarith

theorem noise_decomposition {T d : ℕ}
    (ξ z : Fin T → Fin d → ℝ) (u z₀ : Fin d → ℝ) :
    -(∑ t : Fin T, dot (ξ t) (fun i => z t i - u i)) =
      -(∑ t : Fin T, dot (ξ t) (fun i => z t i - z₀ i)) +
        dot (fun i => ∑ t : Fin T, ξ t i) (fun i => u i - z₀ i) := by
  have hper (t : Fin T) :
      dot (ξ t) (fun i => z t i - u i) =
        dot (ξ t) (fun i => z t i - z₀ i) -
          dot (ξ t) (fun i => u i - z₀ i) := by
    unfold dot
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hcomm :
      (∑ t : Fin T, dot (ξ t) (fun i => u i - z₀ i)) =
        dot (fun i => ∑ t : Fin T, ξ t i) (fun i => u i - z₀ i) := by
    unfold dot
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  simp_rw [hper, Finset.sum_sub_distrib, hcomm]
  ring

noncomputable def linearizedSup {T d : ℕ} (Z : Set (Fin d → ℝ))
    (F z : Fin T → Ω → Fin d → ℝ) (ω : Ω) : ℝ :=
  sSup ((fun u : Fin d → ℝ =>
    ∑ t : Fin T, dot (F t ω) (fun i => z t ω i - u i)) '' Z)

omit [MeasurableSpace Ω] in
theorem projected_regret_fin {T d : ℕ}
    (P : (Fin d → ℝ) → Fin d → ℝ)
    (z Fhat : ℕ → Ω → Fin d → ℝ)
    (Z : Set (Fin d → ℝ)) (eta D : ℝ) (heta : 0 < eta)
    (hne : ∀ a b, sqDist (P a) (P b) ≤ sqDist a b)
    (hupdate : ∀ ω t,
      z (t + 1) ω = P (fun i => z t ω i - eta * Fhat t ω i))
    (hfix : ∀ u ∈ Z, P u = u)
    (hdiam : ∀ ω u, u ∈ Z → sqDist (z 0 ω) u ≤ D ^ 2)
    (ω : Ω) (u : Fin d → ℝ) (hu : u ∈ Z) :
    (∑ t : Fin T, dot (Fhat t ω) (fun i => z t ω i - u i)) ≤
      (D ^ 2 + eta ^ 2 *
        (∑ t : Fin T, sqNorm (Fhat t ω))) / (2 * eta) := by
  have h := projected_regret_bound P (fun t => z t ω)
    (fun t => Fhat t ω) u eta D T heta hne
    (hupdate ω) (hfix u hu) (hdiam ω u hu)
  simpa only [← Fin.sum_univ_eq_sum_range] using h

omit [MeasurableSpace Ω] in
theorem pointwise_bias_sum {T d : ℕ}
    (b z : Fin T → Ω → Fin d → ℝ) (Z : Set (Fin d → ℝ))
    (D bias : ℝ)
    (hbnorm : ∀ t ω, Real.sqrt (sqNorm (b t ω)) ≤ bias)
    (hdiam : ∀ ω t u, u ∈ Z →
      Real.sqrt (sqDist (z t ω) u) ≤ D)
    (ω : Ω) (u : Fin d → ℝ) (hu : u ∈ Z) :
    -(∑ t : Fin T, dot (b t ω) (fun i => z t ω i - u i)) ≤
      (T : ℝ) * D * bias := by
  have hterm (t : Fin T) :
      -(dot (b t ω) (fun i => z t ω i - u i)) ≤ D * bias := by
    have h := dot_le_norm_mul_norm (fun i => -b t ω i)
      (fun i => z t ω i - u i)
    have hneg :
        dot (fun i => -b t ω i) (fun i => z t ω i - u i) =
          -dot (b t ω) (fun i => z t ω i - u i) := by
      unfold dot
      simp only [neg_mul, Finset.sum_neg_distrib]
    have hsq : sqNorm (fun i => -b t ω i) = sqNorm (b t ω) := by
      unfold sqNorm
      simp only [Even.neg_pow (even_two)]
    rw [hneg, hsq] at h
    have hmul := mul_le_mul (hbnorm t ω) (hdiam ω t u hu)
      (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) (hbnorm t ω))
    change Real.sqrt (sqNorm (b t ω)) *
      Real.sqrt (sqNorm (fun i => z t ω i - u i)) ≤ bias * D at hmul
    nlinarith
  calc
    -(∑ t : Fin T, dot (b t ω) (fun i => z t ω i - u i)) =
        ∑ t : Fin T, -(dot (b t ω) (fun i => z t ω i - u i)) := by
          rw [Finset.sum_neg_distrib]
    _ ≤ ∑ _t : Fin T, D * bias :=
      Finset.sum_le_sum (fun t _ => hterm t)
    _ = (T : ℝ) * D * bias := by simp [mul_assoc]

omit [MeasurableSpace Ω] in
theorem linearized_sup_pathwise {T d : ℕ}
    (Z : Set (Fin d → ℝ)) (hZ : Z.Nonempty)
    (z₀ : Fin d → ℝ) (F Fhat b ξ z : Fin T → Ω → Fin d → ℝ)
    (C : Ω → ℝ) (D bias : ℝ)
    (horacle : ∀ t ω i,
      Fhat t ω i = F t ω i + b t ω i + ξ t ω i)
    (hregret : ∀ ω u, u ∈ Z →
      (∑ t : Fin T, dot (Fhat t ω) (fun i => z t ω i - u i)) ≤ C ω)
    (hbias : ∀ ω u, u ∈ Z →
      -(∑ t : Fin T, dot (b t ω) (fun i => z t ω i - u i)) ≤
        (T : ℝ) * D * bias)
    (hdiam : ∀ u ∈ Z,
      Real.sqrt (sqNorm (fun i => u i - z₀ i)) ≤ D)
    (ω : Ω) :
    linearizedSup Z F z ω ≤
      C ω + (T : ℝ) * D * bias -
        (∑ t : Fin T,
          dot (ξ t ω) (fun i => z t ω i - z₀ i)) +
        D * Real.sqrt (sqNorm
          (fun i => ∑ t : Fin T, ξ t ω i)) := by
  classical
  apply csSup_le
  · rcases hZ with ⟨u, hu⟩
    exact ⟨_, ⟨u, hu, rfl⟩⟩
  · intro r hr
    rcases hr with ⟨u, hu, rfl⟩
    have hF (t : Fin T) :
        dot (F t ω) (fun i => z t ω i - u i) =
          dot (Fhat t ω) (fun i => z t ω i - u i) -
            dot (b t ω) (fun i => z t ω i - u i) -
              dot (ξ t ω) (fun i => z t ω i - u i) := by
      unfold dot
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [horacle t ω i]
      ring
    have hnoise := noise_decomposition (fun t => ξ t ω)
      (fun t => z t ω) u z₀
    have hdot := dot_le_D_norm
      (fun i => ∑ t : Fin T, ξ t ω i)
      (fun i => u i - z₀ i) D (hdiam u hu)
    have hsum :
        (∑ t : Fin T, dot (F t ω) (fun i => z t ω i - u i)) =
          (∑ t : Fin T, dot (Fhat t ω) (fun i => z t ω i - u i)) -
          (∑ t : Fin T, dot (b t ω) (fun i => z t ω i - u i)) -
          (∑ t : Fin T, dot (ξ t ω) (fun i => z t ω i - u i)) := by
      simp_rw [hF, Finset.sum_sub_distrib]
    change (∑ t : Fin T, dot (F t ω) (fun i => z t ω i - u i)) ≤ _
    rw [hsum]
    linarith [hregret ω u hu, hbias ω u hu, hnoise, hdot]

theorem expected_linearized_sup [IsProbabilityMeasure μ] {T d : ℕ}
    (Z : Set (Fin d → ℝ)) (hZ : Z.Nonempty)
    (z₀ : Fin d → ℝ) (F Fhat b ξ z : Fin T → Ω → Fin d → ℝ)
    (C : Ω → ℝ) (c D bias V : ℝ) (hD : 0 ≤ D)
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
    (hCmean : (∫ ω, C ω ∂μ) ≤ c)
    (hpred_int : Integrable
      (fun ω => ∑ t : Fin T,
        dot (ξ t ω) (fun i => z t ω i - z₀ i)) μ)
    (hpred_zero :
      (∫ ω, ∑ t : Fin T,
        dot (ξ t ω) (fun i => z t ω i - z₀ i) ∂μ) = 0) :
    (∫ ω, linearizedSup Z F z ω ∂μ) ≤
      c + (T : ℝ) * D * bias + D * Real.sqrt ((T : ℝ) * V) := by
  let M : Ω → ℝ := fun ω =>
    ∑ t : Fin T, dot (ξ t ω) (fun i => z t ω i - z₀ i)
  let N : Ω → ℝ := fun ω =>
    Real.sqrt (sqNorm (fun i => ∑ t : Fin T, ξ t ω i))
  have hNmean : (∫ ω, N ω ∂μ) ≤ Real.sqrt ((T : ℝ) * V) :=
    expected_vector_noise_norm μ ξ V hpair horth hvar hq_int hsqrt_int
  have hright_int : Integrable
      (fun ω => C ω + (T : ℝ) * D * bias - M ω + D * N ω) μ :=
    ((hC_int.add (integrable_const _)).sub hpred_int).add
      (hsqrt_int.const_mul D)
  have hpoint (ω : Ω) :
      linearizedSup Z F z ω ≤
        C ω + (T : ℝ) * D * bias - M ω + D * N ω :=
    linearized_sup_pathwise Z hZ z₀ F Fhat b ξ z C D bias
      horacle hregret hbias hdiam ω
  have hmono := integral_mono_ae hsup_int hright_int
    (Filter.Eventually.of_forall hpoint)
  have heq :
      (∫ ω, C ω + (T : ℝ) * D * bias - M ω + D * N ω ∂μ) =
        (∫ ω, C ω ∂μ) + (T : ℝ) * D * bias -
          (∫ ω, M ω ∂μ) + D * (∫ ω, N ω ∂μ) := by
    calc
      _ = (∫ ω, C ω + (T : ℝ) * D * bias - M ω ∂μ) +
          (∫ ω, D * N ω ∂μ) :=
            integral_add ((hC_int.add (integrable_const _)).sub hpred_int)
              (hsqrt_int.const_mul D)
      _ = ((∫ ω, C ω + (T : ℝ) * D * bias ∂μ) -
          (∫ ω, M ω ∂μ)) + D * (∫ ω, N ω ∂μ) := by
            have hsub :
                (∫ ω, C ω + (T : ℝ) * D * bias - M ω ∂μ) =
                  (∫ ω, C ω + (T : ℝ) * D * bias ∂μ) -
                    (∫ ω, M ω ∂μ) :=
              integral_sub (hC_int.add (integrable_const _)) hpred_int
            rw [hsub, integral_const_mul]
      _ = _ := by
            rw [integral_add hC_int (integrable_const _), integral_const]
            simp only [measureReal_univ_eq_one, one_smul]
  rw [heq, hpred_zero] at hmono
  have hscaled := mul_le_mul_of_nonneg_left hNmean hD
  linarith

end IndirectMultipliers.StochasticGap
