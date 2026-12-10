import IndirectMultipliers.ProbeDrift
import IndirectMultipliers.InverseBinomial
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Second-moment domination for a capped harmonic run with conditional marks. -/

namespace IndirectMultipliers.DriftSecondMoment

open IndirectMultipliers

/-- The finite run-length law determined by survival probabilities. The final
mass at `K` represents a run capped before observing a zero. -/
noncomputable def cappedHarmonicSecond (p : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ n ∈ Finset.range K,
    (survival p n - survival p (n + 1)) * harmonicReal n ^ 2) +
      survival p K * harmonicReal K ^ 2

private theorem finite_survival_parts (S f : ℕ → ℝ) (K : ℕ) :
    (∑ n ∈ Finset.range K, (S n - S (n + 1)) * f n) +
        S K * f K =
      S 0 * f 0 +
        ∑ n ∈ Finset.range K, S (n + 1) * (f (n + 1) - f n) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      nlinarith [ih]

theorem capped_second_tail_sum (p : ℕ → ℝ) (K : ℕ) :
    cappedHarmonicSecond p K =
      ∑ n ∈ Finset.range K,
        survival p (n + 1) *
          (harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2) := by
  have h := finite_survival_parts (survival p)
    (fun n : ℕ => harmonicReal n ^ 2) K
  have hzero : survival p 0 * harmonicReal 0 ^ 2 = 0 := by
    simp [harmonicReal_zero]
  rw [hzero, zero_add] at h
  simpa only [cappedHarmonicSecond] using h

private theorem survival_le_pow (ρ : ℝ) (p : ℕ → ℝ)
    (hρ : 0 ≤ ρ) (hp : ∀ n, 0 ≤ p n ∧ p n ≤ ρ) (k : ℕ) :
    0 ≤ survival p k ∧ survival p k ≤ ρ ^ k := by
  induction k with
  | zero => simp [survival]
  | succ k ih =>
      have hs : survival p (k + 1) = survival p k * p k := by
        simp [survival, Finset.prod_range_succ]
      rw [hs, pow_succ]
      constructor
      · exact mul_nonneg ih.1 (hp k).1
      · exact (mul_le_mul_of_nonneg_right ih.2 (hp k).1).trans
          (mul_le_mul_of_nonneg_left (hp k).2 (pow_nonneg hρ _))

private theorem harmonic_square_increment_nonneg (n : ℕ) :
    0 ≤ harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2 := by
  rw [harmonicReal_square_succ]
  have hH := harmonicReal_nonneg n
  positivity

private theorem geometric_harmonic_square_summable (ρ : ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ => ρ ^ n * harmonicReal n ^ 2) := by
  have hρabs : ‖ρ‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hρ₀] using hρ₁
  have hbound : Summable (fun n : ℕ => (n : ℝ) ^ 2 * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hρabs
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (pow_nonneg hρ₀ _) (sq_nonneg _)
  · intro n
    have hlow := harmonicReal_nonneg n
    have hhigh := harmonicReal_le_nat n
    have hsq : harmonicReal n ^ 2 ≤ (n : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhigh)
        (add_nonneg hlow (Nat.cast_nonneg n))]
    exact mul_le_mul_of_nonneg_left hsq (pow_nonneg hρ₀ _)
  · simpa [mul_comm] using hbound

private theorem geometric_harmonic_increment_summable (ρ : ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun n : ℕ =>
      ρ ^ (n + 1) * (harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2)) := by
  let f : ℕ → ℝ := fun n => ρ ^ n * harmonicReal n ^ 2
  have hf : Summable f := geometric_harmonic_square_summable ρ hρ₀ hρ₁
  have hfun : (fun n : ℕ =>
      ρ ^ (n + 1) * (harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2)) =
      (fun n => f (n + 1) - ρ * f n) := by
    funext n
    simp only [f, pow_succ]
    ring
  rw [hfun]
  exact ((summable_nat_add_iff 1).mpr hf).sub (hf.mul_left ρ)

/-- Infinite tail-sum form of the geometric harmonic second moment. -/
theorem geometric_harmonic_increment_sum (ρ : ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∑' n : ℕ, ρ ^ (n + 1) *
      (harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2)) =
      (-Real.log (1 - ρ)) ^ 2 + li2Series ρ := by
  let f : ℕ → ℝ := fun n => ρ ^ n * harmonicReal n ^ 2
  have hf : Summable f := geometric_harmonic_square_summable ρ hρ₀ hρ₁
  have hshift := hf.tsum_eq_zero_add
  have hf0 : f 0 = 0 := by simp [f, harmonicReal_zero]
  rw [hf0, zero_add] at hshift
  have hfun : (fun n : ℕ =>
      ρ ^ (n + 1) * (harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2)) =
      (fun n => f (n + 1) - ρ * f n) := by
    funext n
    simp only [f, pow_succ]
    ring
  rw [hfun, Summable.tsum_sub ((summable_nat_add_iff 1).mpr hf)
    (hf.mul_left ρ), tsum_mul_left, ← hshift]
  have hweighted :
      (∑' n : ℕ, (1 - ρ) * ρ ^ n * harmonicReal n ^ 2) =
        (1 - ρ) * (∑' n : ℕ, f n) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    simp [f]
    ring
  rw [geometric_harmonic_second_moment ρ hρ₀ hρ₁] at hweighted
  nlinarith [hweighted]

/-- The capped conditional-survival second moment is dominated by the full
geometric run at parameter `ρ`. -/
theorem capped_harmonic_second_le_geometric (ρ : ℝ) (p : ℕ → ℝ)
    (K : ℕ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ ρ) :
    cappedHarmonicSecond p K ≤
      (-Real.log (1 - ρ)) ^ 2 + li2Series ρ := by
  rw [capped_second_tail_sum]
  have hfinite :
      (∑ n ∈ Finset.range K, survival p (n + 1) *
        (harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2)) ≤
      (∑ n ∈ Finset.range K, ρ ^ (n + 1) *
        (harmonicReal (n + 1) ^ 2 - harmonicReal n ^ 2)) := by
    apply Finset.sum_le_sum
    intro n _
    exact mul_le_mul_of_nonneg_right
      (survival_le_pow ρ p hρ₀ hp (n + 1)).2
      (harmonic_square_increment_nonneg n)
  have hinfinite := (geometric_harmonic_increment_summable ρ hρ₀ hρ₁).sum_le_tsum
    (Finset.range K) (by
      intro n _
      exact mul_nonneg (pow_nonneg hρ₀ _)
        (harmonic_square_increment_nonneg n))
  exact hfinite.trans (hinfinite.trans
    (le_of_eq (geometric_harmonic_increment_sum ρ hρ₀ hρ₁)))

noncomputable def cappedDecodedSecond (β : ℝ) (p : ℕ → ℝ) (K : ℕ) : ℝ :=
  (∑ n ∈ Finset.range K,
    (survival p n - survival p (n + 1)) *
      (harmonicReal n / β) ^ 2) +
        survival p K * (harmonicReal K / β) ^ 2

theorem cappedDecodedSecond_eq (β : ℝ) (p : ℕ → ℝ) (K : ℕ)
    (hβ : β ≠ 0) :
    cappedDecodedSecond β p K = cappedHarmonicSecond p K / β ^ 2 := by
  have hterm (n : ℕ) :
      (survival p n - survival p (n + 1)) * (harmonicReal n / β) ^ 2 =
        ((survival p n - survival p (n + 1)) * harmonicReal n ^ 2) / β ^ 2 := by
    field_simp
  unfold cappedDecodedSecond cappedHarmonicSecond
  simp_rw [hterm]
  have hlast : survival p K * (harmonicReal K / β) ^ 2 =
      (survival p K * harmonicReal K ^ 2) / β ^ 2 := by
    field_simp
  rw [hlast, ← Finset.sum_div]
  ring

/-- The manuscript's conditional second-moment bound for the capped decoder.
The `p n` are the conditional mark probabilities after `n` prior marks. -/
theorem capped_decoded_second_bound (β ρ : ℝ) (p : ℕ → ℝ)
    (K : ℕ) (hβ : 0 < β) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ ρ) :
    cappedDecodedSecond β p K ≤
      ((-Real.log (1 - ρ)) ^ 2 + li2Series ρ) / β ^ 2 := by
  rw [cappedDecodedSecond_eq β p K (ne_of_gt hβ)]
  exact div_le_div_of_nonneg_right
    (capped_harmonic_second_le_geometric ρ p K hρ₀ hρ₁ hp)
    (sq_nonneg β)

end IndirectMultipliers.DriftSecondMoment
