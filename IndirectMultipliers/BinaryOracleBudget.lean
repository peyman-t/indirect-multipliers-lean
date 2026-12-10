import IndirectMultipliers.DeadlineLimited
import IndirectMultipliers.ProjectedRegret
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The paper's explicit oracle constants from capped binary decoders.
No independence across coordinates is used in the vector aggregation. -/

namespace IndirectMultipliers.BinaryOracleBudget

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProjectedRegret

noncomputable def cappedMean (p β : ℝ) (K : ℕ) : ℝ :=
  ∑' n : ℕ, (1 - p) * p ^ n * (cappedHarmonicStat K n / β)

noncomputable def cappedSecond (p β : ℝ) (K : ℕ) : ℝ :=
  ∑' n : ℕ, (1 - p) * p ^ n * (cappedHarmonicStat K n / β) ^ 2

/-- A scalar capped decoder has the manuscript's uniform second-moment bound.
The mean bound and variance bound are both used. -/
theorem capped_second_le (p β q Q : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hβ : 0 < β) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hp : p = 1 - Real.exp (-β * q)) :
    cappedSecond p β K ≤ Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2) := by
  have hp₀ : 0 ≤ p := by
    rw [hp]
    have : -β * q ≤ 0 := by nlinarith [mul_nonneg hβ.le hq₀]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr this)
  have hp₁ : p < 1 := by rw [hp]; linarith [Real.exp_pos (-β * q)]
  have hm : 0 ≤ cappedMean p β K := by
    rw [cappedMean, geometric_capped_scaled_mean p β K hp₀ hp₁]
    apply Finset.sum_nonneg
    intro k _
    positivity
  have hvar := (deadline_limited_decoder β p q Q K hK hβ hq₀ hqQ hp).2.1
  have hmean := (deadline_limited_decoder β p q Q K hK hβ hq₀ hqQ hp).1.1
  have hQm : cappedMean p β K ≤ Q := by
    dsimp [cappedMean] at hmean ⊢
    linarith
  have hQ₀ : 0 ≤ Q := hq₀.trans hqQ
  have hsq : cappedMean p β K ^ 2 ≤ Q ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hQm) (add_nonneg hQ₀ hm)]
  change cappedSecond p β K - (cappedMean p β K)^2 ≤
    Real.pi ^ 2 / (6 * β ^ 2) at hvar
  linarith

/-- The scalar truncation bias, with its nonnegative sign. -/
theorem capped_bias_le (p β q Q ρ : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hβ : 0 < β) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hp : p = 1 - Real.exp (-β * q))
    (hρ : ρ = 1 - Real.exp (-β * Q)) :
    0 ≤ q - cappedMean p β K ∧
      q - cappedMean p β K ≤
        ρ ^ (K + 1) / (β * (K + 1) * (1 - ρ)) := by
  simpa [cappedMean, hρ] using
    (deadline_limited_decoder β p q Q K hK hβ hq₀ hqQ hp).1

/-- The variance of one stationary capped decoder, expressed only through its
first two marginal moments. -/
theorem capped_centered_second_le (p β q Q : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hβ : 0 < β) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hp : p = 1 - Real.exp (-β * q)) :
    cappedSecond p β K - (cappedMean p β K)^2 ≤
      Real.pi ^ 2 / (6 * β ^ 2) := by
  change (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)^2) -
    (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β))^2 ≤
      Real.pi ^ 2 / (6 * β ^ 2)
  exact (deadline_limited_decoder β p q Q K hK hβ hq₀ hqQ hp).2.1

theorem sqNorm_append {d m : ℕ} (a : Fin d → ℝ) (b : Fin m → ℝ) :
    sqNorm (Fin.append a b) = sqNorm a + sqNorm b := by
  unfold sqNorm
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem sqNorm_add_le {d : ℕ} (a b : Fin d → ℝ) :
    sqNorm (fun i => a i + b i) ≤ 2 * sqNorm a + 2 * sqNorm b := by
  unfold sqNorm
  calc
    (∑ i, (a i + b i) ^ 2) ≤ ∑ i, (2 * (a i)^2 + 2 * (b i)^2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (a i - b i)]
    _ = 2 * (∑ i, (a i)^2) + 2 * (∑ i, (b i)^2) := by
      simp [Finset.mul_sum, Finset.sum_add_distrib]

/-- Linear aggregation of coordinate second moments under any joint law. -/
theorem joint_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (Y : Ω → Fin d → ℝ)
    (hYint : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) μ)
    (M : Fin d → ℝ)
    (hsecond : ∀ i, (∫ ω, (Y ω i) ^ 2 ∂μ) ≤ M i) :
    Integrable (fun ω => sqNorm (Y ω)) μ ∧
      (∫ ω, sqNorm (Y ω) ∂μ) ≤ ∑ i : Fin d, M i := by
  have hint : Integrable (fun ω => sqNorm (Y ω)) μ := by
    unfold sqNorm
    exact integrable_finset_sum _ (fun i _ => hYint i)
  refine ⟨hint, ?_⟩
  rw [show (fun ω => sqNorm (Y ω)) =
    (fun ω => ∑ i : Fin d, (Y ω i)^2) from rfl,
    integral_finset_sum _ (fun i _ => hYint i)]
  exact Finset.sum_le_sum (fun i _ => hsecond i)

/-- Uniform coordinate moments imply the exact `d` factor, with no
coordinate-independence hypothesis. -/
theorem joint_second_moment_uniform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (Y : Ω → Fin d → ℝ)
    (hYint : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) μ)
    (Q β : ℝ)
    (hsecond : ∀ i, (∫ ω, (Y ω i) ^ 2 ∂μ) ≤
      Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2)) :
    Integrable (fun ω => sqNorm (Y ω)) μ ∧
      (∫ ω, sqNorm (Y ω) ∂μ) ≤
        (d : ℝ) * (Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2)) := by
  have h := joint_second_moment μ Y hYint
    (fun _ => Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2)) hsecond
  refine ⟨h.1, ?_⟩
  calc
    _ ≤ ∑ _i : Fin d, (Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2)) := h.2
    _ = (d : ℝ) * (Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2)) := by
      simp
      ring

/-- Conditional variance budgets also add by coordinates. This needs only
the individual conditional moments, not conditional independence. -/
theorem conditional_joint_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (m : MeasurableSpace Ω)
    (Y : Ω → Fin d → ℝ)
    (hYint : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) μ)
    (M : Fin d → ℝ)
    (hsecond : ∀ i, ∀ᵐ ω ∂μ,
      μ[(fun ω => (Y ω i)^2)|m] ω ≤ M i) :
    ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (Y ω))|m] ω ≤ ∑ i : Fin d, M i := by
  have hsum := condExp_finset_sum (s := Finset.univ)
    (f := fun i ω => (Y ω i)^2) (fun i _ => hYint i) m
  have hleft : (∑ i : Fin d, fun ω => (Y ω i)^2) =
      (fun ω => sqNorm (Y ω)) := by
    funext ω
    simp only [Finset.sum_apply, sqNorm]
  have hright : (∑ i : Fin d, μ[(fun ω => (Y ω i)^2)|m]) =
      (fun ω => ∑ i : Fin d, μ[(fun ω => (Y ω i)^2)|m] ω) := by
    funext ω
    simp only [Finset.sum_apply]
  have hsum' : μ[(fun ω => sqNorm (Y ω))|m] =ᵐ[μ]
      (fun ω => ∑ i : Fin d, μ[(fun ω => (Y ω i)^2)|m] ω) := by
    simpa only [hleft, hright] using hsum
  have hcoord : ∀ᵐ ω ∂μ, ∀ i : Fin d,
      μ[(fun ω => (Y ω i)^2)|m] ω ≤ M i := by
    simpa using ((Finset.eventually_all (Finset.univ : Finset (Fin d))).2
      (fun i _ => hsecond i))
  exact (hsum'.and hcoord).mono (fun ω h => by
    rw [h.1]
    exact Finset.sum_le_sum (fun i _ => h.2 i))

/-- The exact noise budget `V` from per-coordinate conditional variances.
There is no covariance term in a squared Euclidean norm. -/
theorem conditional_centered_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (m : MeasurableSpace Ω)
    (ξ : Ω → Fin d → ℝ)
    (hξint : ∀ i, Integrable (fun ω => (ξ ω i) ^ 2) μ)
    (β : ℝ)
    (hvar : ∀ i, ∀ᵐ ω ∂μ,
      μ[(fun ω => (ξ ω i)^2)|m] ω ≤ Real.pi ^ 2 / (6 * β ^ 2)) :
    ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (ξ ω))|m] ω ≤
      (d : ℝ) * Real.pi ^ 2 / (6 * β ^ 2) := by
  have hsum := condExp_finset_sum (s := Finset.univ)
    (f := fun i ω => (ξ ω i)^2) (fun i _ => hξint i) m
  have hleft : (∑ i : Fin d, fun ω => (ξ ω i)^2) =
      (fun ω => sqNorm (ξ ω)) := by
    funext ω
    simp only [Finset.sum_apply, sqNorm]
  have hright : (∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m]) =
      (fun ω => ∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m] ω) := by
    funext ω
    simp only [Finset.sum_apply]
  have hsum' : μ[(fun ω => sqNorm (ξ ω))|m] =ᵐ[μ]
      (fun ω => ∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m] ω) := by
    simpa only [hleft, hright] using hsum
  have hcoord : ∀ᵐ ω ∂μ, ∀ i : Fin d,
      μ[(fun ω => (ξ ω i)^2)|m] ω ≤
        Real.pi ^ 2 / (6 * β ^ 2) := by
    simpa using ((Finset.eventually_all (Finset.univ : Finset (Fin d))).2
      (fun i _ => hvar i))
  exact (hsum'.and hcoord).mono (fun ω h => by
    rw [h.1]
    calc
      (∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m] ω) ≤
          ∑ _i : Fin d, Real.pi ^ 2 / (6 * β ^ 2) :=
        Finset.sum_le_sum (fun i _ => h.2 i)
      _ = (d : ℝ) * Real.pi ^ 2 / (6 * β ^ 2) := by simp; ring)

/-- A conditional joint noise budget from the capped decoder's exact scalar
variance expression at each coordinate. The conditional moment identities are
the only distributional input; coordinate independence is unnecessary. -/
theorem stationary_conditional_centered_budget
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (m : MeasurableSpace Ω)
    (ξ : Ω → Fin d → ℝ) (p q : Fin d → ℝ)
    (K : ℕ) (hK : 1 ≤ K) (β Q : ℝ) (hβ : 0 < β)
    (hq₀ : ∀ i, 0 ≤ q i) (hqQ : ∀ i, q i ≤ Q)
    (hp : ∀ i, p i = 1 - Real.exp (-β * q i))
    (hξint : ∀ i, Integrable (fun ω => (ξ ω i)^2) μ)
    (hξsecond : ∀ i, ∀ᵐ ω ∂μ,
      μ[(fun ω => (ξ ω i)^2)|m] ω =
        cappedSecond (p i) β K - (cappedMean (p i) β K)^2) :
    ∀ᵐ ω ∂μ, μ[(fun ω => sqNorm (ξ ω))|m] ω ≤
      (d : ℝ) * Real.pi ^ 2 / (6 * β ^ 2) := by
  have hsum := condExp_finset_sum (s := Finset.univ)
    (f := fun i ω => (ξ ω i)^2) (fun i _ => hξint i) m
  have hleft : (∑ i : Fin d, fun ω => (ξ ω i)^2) =
      (fun ω => sqNorm (ξ ω)) := by
    funext ω
    simp only [Finset.sum_apply, sqNorm]
  have hright : (∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m]) =
      (fun ω => ∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m] ω) := by
    funext ω
    simp only [Finset.sum_apply]
  have hsum' : μ[(fun ω => sqNorm (ξ ω))|m] =ᵐ[μ]
      (fun ω => ∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m] ω) := by
    simpa only [hleft, hright] using hsum
  have hcoord : ∀ᵐ ω ∂μ, ∀ i : Fin d,
      μ[(fun ω => (ξ ω i)^2)|m] ω ≤
        Real.pi ^ 2 / (6 * β ^ 2) := by
    simpa using ((Finset.eventually_all (Finset.univ : Finset (Fin d))).2
      (fun i _ => (hξsecond i).mono (fun ω h =>
        h.le.trans (capped_centered_second_le (p i) β (q i) Q K
          hK hβ (hq₀ i) (hqQ i) (hp i)))))
  exact (hsum'.and hcoord).mono (fun ω h => by
    rw [h.1]
    calc
      (∑ i : Fin d, μ[(fun ω => (ξ ω i)^2)|m] ω) ≤
          ∑ _i : Fin d, Real.pi ^ 2 / (6 * β ^ 2) :=
        Finset.sum_le_sum (fun i _ => h.2 i)
      _ = (d : ℝ) * Real.pi ^ 2 / (6 * β ^ 2) := by simp; ring)

/-- The deterministic bias vector has the paper's `√d b_K` bound. -/
theorem capped_bias_sqNorm_le {d : ℕ}
    (p q : Fin d → ℝ) (β Q ρ : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hβ : 0 < β) (hQ₀ : 0 ≤ Q)
    (hq₀ : ∀ i, 0 ≤ q i) (hqQ : ∀ i, q i ≤ Q)
    (hp : ∀ i, p i = 1 - Real.exp (-β * q i))
    (hρ : ρ = 1 - Real.exp (-β * Q)) :
    sqNorm (fun i => q i - cappedMean (p i) β K) ≤
      (d : ℝ) *
        (ρ ^ (K + 1) / (β * (K + 1) * (1 - ρ))) ^ 2 := by
  let B := ρ ^ (K + 1) / (β * (K + 1) * (1 - ρ))
  have hρ₀ : 0 ≤ ρ := by
    rw [hρ]
    have : -β * Q ≤ 0 := by nlinarith [mul_nonneg hβ.le hQ₀]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr this)
  have hρ₁ : ρ < 1 := by rw [hρ]; linarith [Real.exp_pos (-β * Q)]
  have hB : 0 ≤ B := by
    have hden : 0 < β * ((K : ℝ) + 1) * (1 - ρ) :=
      mul_pos (mul_pos hβ (by positivity)) (sub_pos.mpr hρ₁)
    exact div_nonneg (pow_nonneg hρ₀ _) hden.le
  unfold sqNorm
  calc
    (∑ i : Fin d, (q i - cappedMean (p i) β K)^2) ≤
      ∑ _i : Fin d, B^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := capped_bias_le (p i) β (q i) Q ρ K hK hβ
          (hq₀ i) (hqQ i) (hp i) hρ
        nlinarith [mul_nonneg (sub_nonneg.mpr hi.2)
          (add_nonneg hB hi.1)]
    _ = (d : ℝ) * B^2 := by simp

theorem capped_bias_norm_le {d : ℕ}
    (p q : Fin d → ℝ) (β Q ρ : ℝ) (K : ℕ)
    (hK : 1 ≤ K) (hβ : 0 < β) (hQ₀ : 0 ≤ Q)
    (hq₀ : ∀ i, 0 ≤ q i) (hqQ : ∀ i, q i ≤ Q)
    (hp : ∀ i, p i = 1 - Real.exp (-β * q i))
    (hρ : ρ = 1 - Real.exp (-β * Q)) :
    Real.sqrt (sqNorm (fun i => q i - cappedMean (p i) β K)) ≤
      Real.sqrt (d : ℝ) *
        (ρ ^ (K + 1) / (β * (K + 1) * (1 - ρ))) := by
  let B := ρ ^ (K + 1) / (β * (K + 1) * (1 - ρ))
  have hρ₀ : 0 ≤ ρ := by
    rw [hρ]
    have : -β * Q ≤ 0 := by nlinarith [mul_nonneg hβ.le hQ₀]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr this)
  have hρ₁ : ρ < 1 := by rw [hρ]; linarith [Real.exp_pos (-β * Q)]
  have hB : 0 ≤ B := by
    have hden : 0 < β * ((K : ℝ) + 1) * (1 - ρ) :=
      mul_pos (mul_pos hβ (by positivity)) (sub_pos.mpr hρ₁)
    exact div_nonneg (pow_nonneg hρ₀ _) hden.le
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _) hB
  · calc
      sqNorm (fun i => q i - cappedMean (p i) β K) ≤
          (d : ℝ) * B^2 := capped_bias_sqNorm_le p q β Q ρ K
            hK hβ hQ₀ hq₀ hqQ hp hρ
      _ = (Real.sqrt (d : ℝ) * B)^2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- The oracle's primal block is `-∇U + q̂` and its dual block is `-g`.
Only coordinate second moments of `q̂` enter the bound. -/
theorem joint_oracle_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d m : ℕ}
    (grad Y : Ω → Fin d → ℝ) (g : Ω → Fin m → ℝ)
    (hFint : Integrable
      (fun ω => sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
        (fun r => -g ω r))) μ)
    (hYint : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) μ)
    (H Q β C : ℝ)
    (hgrad : ∀ ω, sqNorm (grad ω) ≤ H ^ 2)
    (hg : ∀ ω, sqNorm (g ω) ≤ C ^ 2)
    (hsecond : ∀ i, (∫ ω, (Y ω i) ^ 2 ∂μ) ≤
      Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2)) :
    (∫ ω, sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
      (fun r => -g ω r)) ∂μ) ≤
      2 * H ^ 2 + 2 * (d : ℝ) * Q ^ 2 +
        (d : ℝ) * Real.pi ^ 2 / (3 * β ^ 2) + C ^ 2 := by
  have hY := joint_second_moment_uniform μ Y hYint Q β hsecond
  have hpoint (ω : Ω) :
      sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
        (fun r => -g ω r)) ≤
      2 * H ^ 2 + 2 * sqNorm (Y ω) + C ^ 2 := by
    rw [sqNorm_append]
    have hneggrad : sqNorm (fun i => -grad ω i) = sqNorm (grad ω) := by
      unfold sqNorm
      simp
    have hnegg : sqNorm (fun r => -g ω r) = sqNorm (g ω) := by
      unfold sqNorm
      simp
    rw [hnegg]
    have ha := sqNorm_add_le (fun i => -grad ω i) (Y ω)
    rw [hneggrad] at ha
    linarith [hgrad ω, hg ω]
  have hbound :
      (∫ ω, sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
        (fun r => -g ω r)) ∂μ) ≤
      2 * H ^ 2 + 2 * (∫ ω, sqNorm (Y ω) ∂μ) + C ^ 2 := by
    have hRint : Integrable
        (fun ω => 2 * H ^ 2 + 2 * sqNorm (Y ω) + C ^ 2) μ :=
      ((integrable_const (2 * H ^ 2)).add (hY.1.const_mul 2)).add
        (integrable_const (C ^ 2))
    have hi := integral_mono hFint hRint (fun ω => hpoint ω)
    calc
      _ ≤ ∫ ω, 2 * H ^ 2 + 2 * sqNorm (Y ω) + C ^ 2 ∂μ := hi
      _ = 2 * H ^ 2 + 2 * (∫ ω, sqNorm (Y ω) ∂μ) + C ^ 2 := by
        have hA : Integrable (fun _ : Ω => 2 * H ^ 2) μ := integrable_const _
        have hB : Integrable (fun ω => 2 * sqNorm (Y ω)) μ := hY.1.const_mul 2
        have hC : Integrable (fun _ : Ω => C ^ 2) μ := integrable_const _
        have heq : (fun ω => 2 * H ^ 2 + 2 * sqNorm (Y ω) + C ^ 2) =
            (fun _ : Ω => 2 * H ^ 2) + (fun ω => 2 * sqNorm (Y ω)) +
              (fun _ : Ω => C ^ 2) := rfl
        rw [heq, integral_add' (hA.add hB) hC, integral_add' hA hB,
          integral_const_mul]
        simp [integral_const_mul]
  calc
    _ ≤ 2 * H ^ 2 + 2 * (∫ ω, sqNorm (Y ω) ∂μ) + C ^ 2 := hbound
    _ ≤ 2 * H ^ 2 + 2 * (d : ℝ) *
      (Q ^ 2 + Real.pi ^ 2 / (6 * β ^ 2)) + C ^ 2 := by
        linarith [hY.2]
    _ = 2 * H ^ 2 + 2 * (d : ℝ) * Q ^ 2 +
        (d : ℝ) * Real.pi ^ 2 / (3 * β ^ 2) + C ^ 2 := by ring

/-- The paper's `G²` constant directly from the stationary capped decoder's
coordinate marginal laws. The joint law may correlate every coordinate. -/
theorem stationary_joint_oracle_second_moment
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d m : ℕ}
    (grad Y : Ω → Fin d → ℝ) (g : Ω → Fin m → ℝ)
    (p q : Fin d → ℝ) (K : ℕ)
    (hK : 1 ≤ K) (H Q β C : ℝ)
    (hβ : 0 < β)
    (hq₀ : ∀ i, 0 ≤ q i) (hqQ : ∀ i, q i ≤ Q)
    (hp : ∀ i, p i = 1 - Real.exp (-β * q i))
    (hFint : Integrable
      (fun ω => sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
        (fun r => -g ω r))) μ)
    (hYint : ∀ i, Integrable (fun ω => (Y ω i) ^ 2) μ)
    (hYsecond : ∀ i,
      (∫ ω, (Y ω i) ^ 2 ∂μ) = cappedSecond (p i) β K)
    (hgrad : ∀ ω, sqNorm (grad ω) ≤ H ^ 2)
    (hg : ∀ ω, sqNorm (g ω) ≤ C ^ 2) :
    (∫ ω, sqNorm (Fin.append (fun i => -grad ω i + Y ω i)
      (fun r => -g ω r)) ∂μ) ≤
      2 * H ^ 2 + 2 * (d : ℝ) * Q ^ 2 +
        (d : ℝ) * Real.pi ^ 2 / (3 * β ^ 2) + C ^ 2 := by
  apply joint_oracle_second_moment μ grad Y g hFint hYint H Q β C
    hgrad hg
  intro i
  rw [hYsecond i]
  exact capped_second_le (p i) β (q i) Q K hK hβ
    (hq₀ i) (hqQ i) (hp i)

end IndirectMultipliers.BinaryOracleBudget
