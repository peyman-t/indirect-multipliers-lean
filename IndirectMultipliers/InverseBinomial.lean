import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
The geometric run-length law and harmonic inverse-binomial estimator from
Proposition `prop:ibs` of the manuscript. Sums below are over the exact mass
`(1-p) p^n` on `ℕ`, where `n` marks precede the first zero.
-/

namespace IndirectMultipliers

noncomputable def harmonicReal (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)

theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal]

theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + 1 / ((n : ℝ) + 1) := by
  simp [harmonicReal, Finset.sum_range_succ]

theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n := by
  unfold harmonicReal
  apply Finset.sum_nonneg
  intro k _
  positivity

theorem harmonicReal_le_nat (n : ℕ) : harmonicReal n ≤ (n : ℝ) := by
  induction n with
  | zero => simp [harmonicReal]
  | succ n ih =>
      rw [harmonicReal_succ]
      have hden : 0 < (n : ℝ) + 1 := by positivity
      have hrec : 1 / ((n : ℝ) + 1) ≤ 1 :=
        (div_le_iff₀ hden).2 (by nlinarith [show (0 : ℝ) ≤ n by positivity])
      push_cast
      linarith

theorem harmonicReal_square_succ (n : ℕ) :
    harmonicReal (n + 1)^2 - harmonicReal n^2 =
      2 * harmonicReal n / ((n : ℝ) + 1) +
        1 / (((n : ℝ) + 1)^2) := by
  rw [harmonicReal_succ]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem summable_pow_harmonic_sq {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun n : ℕ => p ^ n * harmonicReal n^2) := by
  have hpabs : ‖p‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have hbound : Summable (fun n : ℕ => (n : ℝ)^2 * p ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hpabs
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (pow_nonneg hp₀ _) (sq_nonneg _)
  · intro n
    have hlow := harmonicReal_nonneg n
    have hhigh := harmonicReal_le_nat n
    have hsq : harmonicReal n^2 ≤ (n : ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhigh)
        (add_nonneg hlow (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hp₀ _)
  · simpa [mul_comm] using hbound

noncomputable def li2Series (p : ℝ) : ℝ :=
  ∑' n : ℕ, p ^ (n + 1) / (((n : ℝ) + 1)^2)

private theorem summable_li2_terms {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun n : ℕ => p ^ (n + 1) / (((n : ℝ) + 1)^2)) := by
  have hgeom : Summable (fun n : ℕ => p ^ (n + 1)) := by
    simpa [pow_succ, mul_comm] using
      (summable_geometric_of_lt_one hp₀ hp₁).mul_left p
  apply Summable.of_nonneg_of_le
  · intro n
    positivity
  · intro n
    have hden : (1 : ℝ) ≤ ((n : ℝ) + 1)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_self (pow_nonneg hp₀ _) hden
  · exact hgeom

/-- The finite reciprocal convolution identity used to square the logarithm
power series. -/
private theorem reciprocal_convolution_coeff (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      1 / (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1))) =
      2 * harmonicReal (n + 1) / ((n : ℝ) + 2) := by
  have hsym :
      (∑ k ∈ Finset.range (n + 1),
        1 / (((n - k : ℕ) : ℝ) + 1)) = harmonicReal (n + 1) := by
    simpa [harmonicReal] using
      (Finset.sum_range_reflect
        (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) (n + 1))
  calc
    (∑ k ∈ Finset.range (n + 1),
      1 / (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1))) =
        ∑ k ∈ Finset.range (n + 1),
          (1 / ((k : ℝ) + 1) +
            1 / (((n - k : ℕ) : ℝ) + 1)) / ((n : ℝ) + 2) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.cast_sub hkn]
      have hkden : (k : ℝ) + 1 ≠ 0 := by positivity
      have hnkden : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by
        have hkr : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        linarith
      have hnden : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    _ = ((∑ k ∈ Finset.range (n + 1),
        (1 / ((k : ℝ) + 1) +
          1 / (((n - k : ℕ) : ℝ) + 1)))) / ((n : ℝ) + 2) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = (harmonicReal (n + 1) + harmonicReal (n + 1)) /
          ((n : ℝ) + 2) := by
      rw [Finset.sum_add_distrib]
      rw [hsym]
      rfl
    _ = 2 * harmonicReal (n + 1) / ((n : ℝ) + 2) := by ring

noncomputable def harmonicCross (p : ℝ) : ℝ :=
  ∑' n : ℕ, p ^ (n + 1) * harmonicReal n / ((n : ℝ) + 1)

private theorem summable_cross_terms {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun n : ℕ => p ^ (n + 1) * harmonicReal n / ((n : ℝ) + 1)) := by
  have hgeom : Summable (fun n : ℕ => p ^ (n + 1)) := by
    simpa [pow_succ, mul_comm] using
      (summable_geometric_of_lt_one hp₀ hp₁).mul_left p
  apply Summable.of_nonneg_of_le
  · intro n
    exact div_nonneg (mul_nonneg (pow_nonneg hp₀ _) (harmonicReal_nonneg n))
      (by positivity)
  · intro n
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hfrac : harmonicReal n / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ hden).2 (by linarith [harmonicReal_le_nat n])
    calc
      p ^ (n + 1) * harmonicReal n / ((n : ℝ) + 1) =
          p ^ (n + 1) * (harmonicReal n / ((n : ℝ) + 1)) := by ring
      _ ≤ p ^ (n + 1) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (pow_nonneg hp₀ _)
      _ = p ^ (n + 1) := by ring
  · exact hgeom

private theorem logarithm_cauchy_coeff (p : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (p ^ (k + 1) / ((k : ℝ) + 1)) *
        (p ^ (n - k + 1) / (((n - k : ℕ) : ℝ) + 1))) =
      2 * (p ^ (n + 2) * harmonicReal (n + 1) / ((n : ℝ) + 2)) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      (p ^ (k + 1) / ((k : ℝ) + 1)) *
          (p ^ (n - k + 1) / (((n - k : ℕ) : ℝ) + 1)) =
        p ^ (n + 2) *
          (1 / (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1))) := by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : k + 1 + (n - k + 1) = n + 2 := by omega
    calc
      _ = (p ^ (k + 1) * p ^ (n - k + 1)) /
            (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1)) := by
        have hkden : (k : ℝ) + 1 ≠ 0 := by positivity
        have hnkden : (((n - k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      _ = p ^ (n + 2) /
            (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1)) := by
        rw [← pow_add, hexp]
      _ = p ^ (n + 2) *
            (1 / (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1))) := by ring
  calc
    (∑ k ∈ Finset.range (n + 1),
      (p ^ (k + 1) / ((k : ℝ) + 1)) *
        (p ^ (n - k + 1) / (((n - k : ℕ) : ℝ) + 1))) =
      ∑ k ∈ Finset.range (n + 1), p ^ (n + 2) *
        (1 / (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1))) := by
      apply Finset.sum_congr rfl
      exact hterm
    _ = p ^ (n + 2) *
          (∑ k ∈ Finset.range (n + 1),
            1 / (((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) + 1))) := by
      rw [Finset.mul_sum]
    _ = p ^ (n + 2) *
          (2 * harmonicReal (n + 1) / ((n : ℝ) + 2)) := by
      rw [reciprocal_convolution_coeff]
    _ = 2 * (p ^ (n + 2) * harmonicReal (n + 1) / ((n : ℝ) + 2)) := by ring

/-- The cross series in the harmonic second moment is half the square of the
logarithm series. -/
theorem logarithm_square_eq_two_harmonic_cross (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (-Real.log (1 - p))^2 = 2 * harmonicCross p := by
  have hpabs : |p| < 1 := by rw [abs_of_nonneg hp₀]; exact hp₁
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hpabs
  let f : ℕ → ℝ := fun n => p ^ (n + 1) / ((n : ℝ) + 1)
  have hf : Summable f := by simpa [f] using hlog.summable
  have hfnorm_eq : (fun n => ‖f n‖) = f := by
    funext n
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]
  have hfnorm : Summable (fun n => ‖f n‖) := by rw [hfnorm_eq]; exact hf
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfnorm hfnorm
  have hsum : (∑' n, f n) = -Real.log (1 - p) := by
    simpa [f] using hlog.tsum_eq
  rw [hsum] at hprod
  have hshift : harmonicCross p =
      ∑' n : ℕ, p ^ (n + 2) * harmonicReal (n + 1) / ((n : ℝ) + 2) := by
    have h := (summable_cross_terms hp₀ hp₁).tsum_eq_zero_add
    calc
      harmonicCross p =
          ∑' n : ℕ, p ^ (n + 1) * harmonicReal n / ((n : ℝ) + 1) := rfl
      _ = ∑' n : ℕ, p ^ ((n + 1) + 1) * harmonicReal (n + 1) /
            (((n + 1 : ℕ) : ℝ) + 1) := by
        simpa [harmonicReal_zero] using h
      _ = ∑' n : ℕ, p ^ (n + 2) * harmonicReal (n + 1) /
            ((n : ℝ) + 2) := by
        apply tsum_congr
        intro n
        push_cast
        ring
  calc
    (-Real.log (1 - p))^2 =
        (-Real.log (1 - p)) * (-Real.log (1 - p)) := by ring
    _ = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1), f k * f (n - k) := hprod
    _ = ∑' n : ℕ,
          2 * (p ^ (n + 2) * harmonicReal (n + 1) / ((n : ℝ) + 2)) := by
      apply tsum_congr
      intro n
      exact logarithm_cauchy_coeff p n
    _ = 2 * (∑' n : ℕ,
          p ^ (n + 2) * harmonicReal (n + 1) / ((n : ℝ) + 2)) := by
      rw [tsum_mul_left]
    _ = 2 * harmonicCross p := by rw [← hshift]

private theorem summable_pow_harmonic {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun n : ℕ => p ^ n * harmonicReal n) := by
  have hpabs : ‖p‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have hbound : Summable (fun n : ℕ => (n : ℝ) * p ^ n) := by
    simpa [mul_comm] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hpabs)
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (pow_nonneg hp₀ _) (harmonicReal_nonneg n)
  · intro n
    exact mul_le_mul_of_nonneg_left (harmonicReal_le_nat n) (pow_nonneg hp₀ _)
  · simpa [mul_comm] using hbound

/-- The geometric law is normalized. -/
theorem geometric_run_mass_one (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p ^ n) = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hp₀ hp₁]
  have hne : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp₁)
  field_simp

/-- Exact mean of the harmonic inverse-binomial statistic under the geometric
run-length mass `(1-p)p^n`. -/
theorem geometric_harmonic_mean (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n) = -Real.log (1 - p) := by
  have hpabs : |p| < 1 := by rw [abs_of_nonneg hp₀]; exact hp₁
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hpabs
  have hG := summable_pow_harmonic hp₀ hp₁
  let G : ℝ := ∑' n : ℕ, p ^ n * harmonicReal n
  have hshift : G = ∑' n : ℕ, p ^ (n + 1) * harmonicReal (n + 1) := by
    have h := hG.tsum_eq_zero_add
    simpa [G, harmonicReal_zero] using h
  have hseries : G = p * G - Real.log (1 - p) := by
    calc
      G = ∑' n : ℕ, p ^ (n + 1) * harmonicReal (n + 1) := hshift
      _ = ∑' n : ℕ, (p * (p ^ n * harmonicReal n) +
            p ^ (n + 1) / ((n : ℝ) + 1)) := by
        apply tsum_congr
        intro n
        rw [harmonicReal_succ, pow_succ]
        ring
      _ = p * G - Real.log (1 - p) := by
        rw [(hG.mul_left p).tsum_add hlog.summable]
        rw [tsum_mul_left, hlog.tsum_eq]
        ring
  calc
    (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n) = (1 - p) * G := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      ring
    _ = -Real.log (1 - p) := by linarith [hseries]

/-- The exact mean number of probes, counting the final zero, under the
geometric run-length law. -/
theorem geometric_probe_mean (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p ^ n * ((n : ℝ) + 1)) = 1 / (1 - p) := by
  have hpabs : ‖p‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have hchoose :
      (∑' n : ℕ, (((n + 1).choose 1 : ℕ) : ℝ) * p ^ n) =
        1 / (1 - p)^2 := by
    simpa using (tsum_choose_mul_geometric_of_norm_lt_one 1 hpabs)
  have hsum :
      (∑' n : ℕ, ((n : ℝ) + 1) * p ^ n) = 1 / (1 - p)^2 := by
    convert hchoose using 1 with n
    simp [Nat.choose_one_right, Nat.cast_add]
  have hterms :
      (fun n : ℕ => (1 - p) * p ^ n * ((n : ℝ) + 1)) =
        (fun n : ℕ => (1 - p) * (((n : ℝ) + 1) * p ^ n)) := by
    funext n
    ring
  rw [hterms, tsum_mul_left, hsum]
  have hne : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp₁)
  field_simp
  ring

/-- Exact second moment of the harmonic statistic under the geometric
run-length law. -/
theorem geometric_harmonic_second_moment (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n^2) =
      (-Real.log (1 - p))^2 + li2Series p := by
  have hG₂ := summable_pow_harmonic_sq hp₀ hp₁
  have hcross := summable_cross_terms hp₀ hp₁
  have hli₂ := summable_li2_terms hp₀ hp₁
  let G₂ : ℝ := ∑' n : ℕ, p ^ n * harmonicReal n^2
  have hshift : G₂ = ∑' n : ℕ, p ^ (n + 1) * harmonicReal (n + 1)^2 := by
    have h := hG₂.tsum_eq_zero_add
    simpa [G₂, harmonicReal_zero] using h
  have hterm (n : ℕ) :
      p ^ (n + 1) * harmonicReal (n + 1)^2 =
        (p * (p ^ n * harmonicReal n^2) +
          2 * (p ^ (n + 1) * harmonicReal n / ((n : ℝ) + 1))) +
          p ^ (n + 1) / (((n : ℝ) + 1)^2) := by
    have hsq := harmonicReal_square_succ n
    calc
      _ = p ^ (n + 1) *
            (harmonicReal n^2 + 2 * harmonicReal n / ((n : ℝ) + 1) +
              1 / (((n : ℝ) + 1)^2)) := by
        congr 1
        linarith [hsq]
      _ = (p * (p ^ n * harmonicReal n^2) +
            2 * (p ^ (n + 1) * harmonicReal n / ((n : ℝ) + 1))) +
            p ^ (n + 1) / (((n : ℝ) + 1)^2) := by
        rw [pow_succ]
        ring
  have hseries : G₂ = p * G₂ + 2 * harmonicCross p + li2Series p := by
    calc
      G₂ = ∑' n : ℕ, p ^ (n + 1) * harmonicReal (n + 1)^2 := hshift
      _ = ∑' n : ℕ,
          ((p * (p ^ n * harmonicReal n^2) +
            2 * (p ^ (n + 1) * harmonicReal n / ((n : ℝ) + 1))) +
            p ^ (n + 1) / (((n : ℝ) + 1)^2)) := by
        apply tsum_congr
        exact hterm
      _ = p * G₂ + 2 * harmonicCross p + li2Series p := by
        rw [(hG₂.mul_left p |>.add (hcross.mul_left 2)).tsum_add hli₂]
        rw [(hG₂.mul_left p).tsum_add (hcross.mul_left 2)]
        simp [G₂, harmonicCross, li2Series, tsum_mul_left]
  have hweighted :
      (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n^2) =
        (1 - p) * G₂ := by
    have hterms :
        (fun n : ℕ => (1 - p) * p ^ n * harmonicReal n^2) =
          (fun n : ℕ => (1 - p) * (p ^ n * harmonicReal n^2)) := by
      funext n
      ring
    rw [hterms, tsum_mul_left]
  have hlogcross := logarithm_square_eq_two_harmonic_cross p hp₀ hp₁
  rw [hweighted]
  linarith [hseries, hlogcross]

/-- Exact variance of the harmonic statistic under the geometric law. -/
theorem geometric_harmonic_variance (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n^2) -
      (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n)^2 =
        li2Series p := by
  rw [geometric_harmonic_second_moment p hp₀ hp₁,
    geometric_harmonic_mean p hp₀ hp₁]
  ring

/-- Restores the scale `β` used by the estimator `H_R/β`. -/
theorem geometric_scaled_harmonic_variance (p β : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hβ : β ≠ 0) :
    (∑' n : ℕ, (1 - p) * p ^ n * (harmonicReal n / β)^2) -
      (∑' n : ℕ, (1 - p) * p ^ n * (harmonicReal n / β))^2 =
        li2Series p / β^2 := by
  have hmean :
      (∑' n : ℕ, (1 - p) * p ^ n * (harmonicReal n / β)) =
        (1 / β) * (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n) := by
    have hterm :
        (fun n : ℕ => (1 - p) * p ^ n * (harmonicReal n / β)) =
          (fun n : ℕ => (1 / β) * ((1 - p) * p ^ n * harmonicReal n)) := by
      funext n
      field_simp
    rw [hterm, tsum_mul_left]
  have hsecond :
      (∑' n : ℕ, (1 - p) * p ^ n * (harmonicReal n / β)^2) =
        (1 / β^2) * (∑' n : ℕ, (1 - p) * p ^ n * harmonicReal n^2) := by
    have hterm :
        (fun n : ℕ => (1 - p) * p ^ n * (harmonicReal n / β)^2) =
          (fun n : ℕ => (1 / β^2) * ((1 - p) * p ^ n * harmonicReal n^2)) := by
      funext n
      field_simp
    rw [hterm, tsum_mul_left]
  rw [hmean, hsecond, geometric_harmonic_mean p hp₀ hp₁,
    geometric_harmonic_second_moment p hp₀ hp₁]
  field_simp

/-- Under exponential marking, the scaled inverse-binomial harmonic mean is
the price `q`. -/
theorem inverse_binomial_unbiased (β p q : ℝ)
    (hβ : 0 < β) (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hrelation : p = 1 - Real.exp (-β * q)) :
    (∑' n : ℕ, (1 - p) * p ^ n * (harmonicReal n / β)) = q := by
  have hterm :
      (fun n : ℕ => (1 - p) * p ^ n * (harmonicReal n / β)) =
        (fun n : ℕ => (1 / β) * ((1 - p) * p ^ n * harmonicReal n)) := by
    funext n
    field_simp
  rw [hterm, tsum_mul_left, geometric_harmonic_mean p hp₀ hp₁]
  have hsurvival : 1 - p = Real.exp (-β * q) := by rw [hrelation]; ring
  rw [hsurvival, Real.log_exp]
  have hβne : β ≠ 0 := ne_of_gt hβ
  field_simp

/-- Under exponential marking, the expected number of probes is `exp(βq)`. -/
theorem inverse_binomial_expected_probes (β p q : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hrelation : p = 1 - Real.exp (-β * q)) :
    (∑' n : ℕ, (1 - p) * p ^ n * ((n : ℝ) + 1)) =
      Real.exp (β * q) := by
  rw [geometric_probe_mean p hp₀ hp₁]
  have hsurvival : 1 - p = Real.exp (-β * q) := by rw [hrelation]; ring
  rw [hsurvival, show -β * q = -(β * q) by ring, Real.exp_neg]
  simp

/-- Basel's sum gives the uniform dilogarithm bound. -/
theorem li2_le_pi_sq_div_six_of_basel (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1)
    (hzeta : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ)^2)
      (Real.pi^2 / 6)) :
    li2Series p ≤ Real.pi^2 / 6 := by
  have hshiftSummable :
      Summable (fun n : ℕ => (1 : ℝ) / (((n : ℝ) + 1)^2)) := by
    have h := (summable_nat_add_iff 1).mpr hzeta.summable
    convert h using 1 with n
    push_cast
    ring
  have hshiftValue :
      (∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1)^2)) =
        Real.pi^2 / 6 := by
    have h := hzeta.summable.tsum_eq_zero_add
    rw [hzeta.tsum_eq] at h
    simpa [Nat.cast_add] using h.symm
  have hterm (n : ℕ) :
      p ^ (n + 1) / (((n : ℝ) + 1)^2) ≤
        1 / (((n : ℝ) + 1)^2) := by
    have hpow : p ^ (n + 1) ≤ (1 : ℝ) := by
      simpa using pow_le_pow_left₀ hp₀ (le_of_lt hp₁) (n + 1)
    exact div_le_div_of_nonneg_right hpow (by positivity)
  have hbound := (summable_li2_terms hp₀ hp₁).tsum_le_tsum hterm hshiftSummable
  change li2Series p ≤
    (∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1)^2)) at hbound
  rw [hshiftValue] at hbound
  exact hbound

/-- The uniform dilogarithm bound for the geometric parameter `0 ≤ p < 1`. -/
theorem li2_le_pi_sq_div_six (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    li2Series p ≤ Real.pi^2 / 6 :=
  li2_le_pi_sq_div_six_of_basel p hp₀ hp₁ hasSum_zeta_two

/-- The harmonic estimator's variance is at most `π²/(6β²)`. -/
theorem geometric_scaled_harmonic_variance_le (p β : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hβ : β ≠ 0) :
    (∑' n : ℕ, (1 - p) * p ^ n * (harmonicReal n / β)^2) -
      (∑' n : ℕ, (1 - p) * p ^ n * (harmonicReal n / β))^2 ≤
        Real.pi^2 / (6 * β^2) := by
  rw [geometric_scaled_harmonic_variance p β hp₀ hp₁ hβ]
  have hβsq : 0 ≤ β^2 := sq_nonneg β
  have h := div_le_div_of_nonneg_right (li2_le_pi_sq_div_six p hp₀ hp₁) hβsq
  convert h using 1; ring

end IndirectMultipliers
