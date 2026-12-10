import IndirectMultipliers.BinaryOracleBudget
import IndirectMultipliers.DriftSecondMoment

/-! Equality of the geometric capped decoder's infinite weighted moment and
the finite survival-tail formula used by the conditional probe process. -/

namespace IndirectMultipliers.CappedSecondIdentity

set_option maxHeartbeats 1000000

open IndirectMultipliers
open IndirectMultipliers.BinaryOracleBudget
open IndirectMultipliers.DriftSecondMoment

theorem capped_second_eq_finite_survival (p β : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hβ : 0 < β) :
    cappedSecond p β K =
      ∑ j ∈ Finset.range K, p^(j + 1) *
        (harmonicReal (j + 1)^2 - harmonicReal j^2) / β^2 := by
  let f : ℕ → ℝ := fun n =>
    (1 - p) * p^n * (cappedHarmonicStat K n / β)^2
  have hcap (n : ℕ) :
      0 ≤ cappedHarmonicStat K n / β ∧
      cappedHarmonicStat K n / β ≤ harmonicReal K / β := by
    have h₀ : 0 ≤ cappedHarmonicStat K n := by
      unfold cappedHarmonicStat
      exact harmonicReal_nonneg _
    have h₁ : cappedHarmonicStat K n ≤ harmonicReal K := by
      unfold cappedHarmonicStat
      exact harmonicReal_mono (Nat.min_le_right n K)
    exact ⟨div_nonneg h₀ hβ.le,
      div_le_div_of_nonneg_right h₁ hβ.le⟩
  have hf : Summable f := by
    have hmajor : Summable (fun n : ℕ =>
        (1 - p) * p^n * (harmonicReal K / β)^2) := by
      convert ((summable_geometric_of_lt_one hp₀ hp₁).mul_left
        ((1 - p) * (harmonicReal K / β)^2)) using 1 with n
      ring
    apply Summable.of_nonneg_of_le
    · intro n
      exact mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hp₁.le) (pow_nonneg hp₀ _))
        (sq_nonneg _)
    · intro n
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hcap n).1 (hcap n).2 2)
        (mul_nonneg (sub_nonneg.mpr hp₁.le) (pow_nonneg hp₀ _))
    · exact hmajor
  have hsplit := hf.sum_add_tsum_nat_add K
  have hfinite : (∑ n ∈ Finset.range K, f n) =
      ∑ n ∈ Finset.range K, (1 - p) * p^n *
        (harmonicReal n / β)^2 := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnK : n ≤ K := Nat.le_of_lt (Finset.mem_range.mp hn)
    simp [f, cappedHarmonicStat, Nat.min_eq_left hnK]
  have htailterm (n : ℕ) :
      f (n + K) = p^K * (harmonicReal K / β)^2 *
        ((1 - p) * p^n) := by
    have hKn : K ≤ n + K := Nat.le_add_left K n
    simp [f, cappedHarmonicStat, Nat.min_eq_right hKn, pow_add]
    ring
  have htail : (∑' n : ℕ, f (n + K)) =
      p^K * (harmonicReal K / β)^2 := by
    calc
      _ = ∑' n : ℕ, p^K * (harmonicReal K / β)^2 *
          ((1 - p) * p^n) := by
            apply tsum_congr
            exact htailterm
      _ = p^K * (harmonicReal K / β)^2 *
          (∑' n : ℕ, (1 - p) * p^n) := tsum_mul_left
      _ = p^K * (harmonicReal K / β)^2 := by
        rw [geometric_run_mass_one p hp₀ hp₁]
        ring
  have hdist : cappedSecond p β K =
      (∑ n ∈ Finset.range K, (1 - p) * p^n *
        (harmonicReal n / β)^2) +
      p^K * (harmonicReal K / β)^2 := by
    change (∑' n : ℕ, f n) = _
    rw [← hsplit, hfinite, htail]
  have hdecoded : cappedDecodedSecond β (fun _ => p) K =
      (∑ n ∈ Finset.range K, (1 - p) * p^n *
        (harmonicReal n / β)^2) +
      p^K * (harmonicReal K / β)^2 := by
    unfold cappedDecodedSecond
    have hs (n : ℕ) : survival (fun _ => p) n = p^n := by
      simp [survival]
    simp_rw [hs]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [pow_succ]
    ring
  have hserieseq : cappedSecond p β K =
      cappedDecodedSecond β (fun _ => p) K := hdist.trans hdecoded.symm
  rw [hserieseq]
  rw [cappedDecodedSecond_eq β (fun _ => p) K (ne_of_gt hβ),
    capped_second_tail_sum]
  simp [survival]
  rw [Finset.sum_div]

end IndirectMultipliers.CappedSecondIdentity
