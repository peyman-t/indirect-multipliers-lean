import IndirectMultipliers.InverseBinomial
import IndirectMultipliers.BinaryStatistics

/-!
The deadline-limited harmonic decoder of manuscript Proposition `prop:truncate`.
-/

namespace IndirectMultipliers

noncomputable def cappedHarmonicStat (K n : ℕ) : ℝ := harmonicReal (min n K)

noncomputable def cappedProbeCount (K n : ℕ) : ℝ := ((min (n + 1) K : ℕ) : ℝ)

theorem cappedProbeCount_nonneg (K n : ℕ) : 0 ≤ cappedProbeCount K n := by
  unfold cappedProbeCount
  exact Nat.cast_nonneg _

theorem cappedProbeCount_le_full (K n : ℕ) :
    cappedProbeCount K n ≤ (n : ℝ) + 1 := by
  have h : ((min (n + 1) K : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.min_le_left (n + 1) K)
  simp [cappedProbeCount, Nat.cast_add] at h ⊢

theorem cappedHarmonicStat_zero (K : ℕ) : cappedHarmonicStat K 0 = 0 := by
  simp [cappedHarmonicStat, harmonicReal_zero]

theorem cappedHarmonicStat_succ (K n : ℕ) :
    cappedHarmonicStat K (n + 1) = cappedHarmonicStat K n +
      (if n < K then 1 / ((n : ℝ) + 1) else 0) := by
  by_cases h : n < K
  · have hn : n + 1 ≤ K := h
    simp [cappedHarmonicStat, Nat.min_eq_left (Nat.le_of_lt h),
      Nat.min_eq_left hn, h, harmonicReal_succ]
  · have hk : K ≤ n := Nat.le_of_not_gt h
    have hks : K ≤ n + 1 := hk.trans (Nat.le_succ n)
    simp [cappedHarmonicStat, Nat.min_eq_right hk, Nat.min_eq_right hks, h]

theorem cappedHarmonicStat_nonneg (K n : ℕ) : 0 ≤ cappedHarmonicStat K n :=
  harmonicReal_nonneg _

theorem cappedHarmonicStat_le_cap (K n : ℕ) : cappedHarmonicStat K n ≤ (K : ℝ) := by
  calc
    cappedHarmonicStat K n ≤ ((min n K : ℕ) : ℝ) := harmonicReal_le_nat _
    _ ≤ K := by exact_mod_cast Nat.min_le_right n K

private theorem summable_pow_cappedHarmonicStat {p : ℝ} (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun n : ℕ => p^n * cappedHarmonicStat K n) := by
  have hgeom := (summable_geometric_of_lt_one hp₀ hp₁).mul_left (K : ℝ)
  apply Summable.of_nonneg_of_le
  · intro n
    exact mul_nonneg (pow_nonneg hp₀ _) (cappedHarmonicStat_nonneg K n)
  · intro n
    exact mul_le_mul_of_nonneg_left (cappedHarmonicStat_le_cap K n)
      (pow_nonneg hp₀ _)
  · simpa [mul_comm] using hgeom

/-- The exact capped mean is the finite harmonic power sum. -/
theorem geometric_capped_harmonic_mean (p : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p^n * cappedHarmonicStat K n) =
      ∑ k ∈ Finset.range K, p^(k + 1) / ((k : ℝ) + 1) := by
  have hG := summable_pow_cappedHarmonicStat K hp₀ hp₁
  let G : ℝ := ∑' n : ℕ, p^n * cappedHarmonicStat K n
  have hshift : G = ∑' n : ℕ, p^(n + 1) * cappedHarmonicStat K (n + 1) := by
    have h := hG.tsum_eq_zero_add
    simpa [G, cappedHarmonicStat_zero] using h
  let f : ℕ → ℝ := fun n => if n < K then p^(n + 1) / ((n : ℝ) + 1) else 0
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s := Finset.range K)
    intro n hn
    have hnot : ¬ n < K := by simpa using hn
    simp [f, hnot]
  have hfinite : (∑' n : ℕ, f n) =
      ∑ n ∈ Finset.range K, p^(n + 1) / ((n : ℝ) + 1) := by
    rw [tsum_eq_sum (s := Finset.range K)]
    · apply Finset.sum_congr rfl
      intro n hn
      simp [f, Finset.mem_range.mp hn]
    · intro n hn
      have hnot : ¬ n < K := by simpa using hn
      simp [f, hnot]
  have hseries : G = p * G + ∑' n : ℕ, f n := by
    calc
      G = ∑' n : ℕ, p^(n + 1) * cappedHarmonicStat K (n + 1) := hshift
      _ = ∑' n : ℕ, (p * (p^n * cappedHarmonicStat K n) + f n) := by
        apply tsum_congr
        intro n
        rw [cappedHarmonicStat_succ, pow_succ]
        dsimp [f]
        split_ifs <;> ring
      _ = p * G + ∑' n : ℕ, f n := by
        rw [(hG.mul_left p).tsum_add hf, tsum_mul_left]
  calc
    (∑' n : ℕ, (1 - p) * p^n * cappedHarmonicStat K n) = (1 - p) * G := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      ring
    _ = ∑ k ∈ Finset.range K, p^(k + 1) / ((k : ℝ) + 1) := by
      rw [hfinite] at hseries
      linarith

/-- The actual capped number of probes is at most the full geometric stopping
time, in expectation. -/
theorem geometric_capped_probe_mean_le (p : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p^n * cappedProbeCount K n) ≤ 1 / (1 - p) := by
  have hpabs : ‖p‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have hfull : Summable (fun n : ℕ => (1 - p) * p^n * ((n : ℝ) + 1)) := by
    have h := summable_choose_mul_geometric_of_norm_lt_one 1 hpabs
    convert h.mul_left (1 - p) using 1 with n
    simp [Nat.choose_one_right, Nat.cast_add]
    ring_nf
  have hcap : Summable (fun n : ℕ => (1 - p) * p^n * cappedProbeCount K n) := by
    apply Summable.of_nonneg_of_le
    · intro n
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hp₁))
        (pow_nonneg hp₀ _)) (cappedProbeCount_nonneg K n)
    · intro n
      exact mul_le_mul_of_nonneg_left (cappedProbeCount_le_full K n)
        (mul_nonneg (sub_nonneg.mpr (le_of_lt hp₁)) (pow_nonneg hp₀ _))
    · exact hfull
  have hterm (n : ℕ) :
      (1 - p) * p^n * cappedProbeCount K n ≤
        (1 - p) * p^n * ((n : ℝ) + 1) := by
    exact mul_le_mul_of_nonneg_left (cappedProbeCount_le_full K n)
      (mul_nonneg (sub_nonneg.mpr (le_of_lt hp₁)) (pow_nonneg hp₀ _))
  calc
    (∑' n : ℕ, (1 - p) * p^n * cappedProbeCount K n) ≤
        (∑' n : ℕ, (1 - p) * p^n * ((n : ℝ) + 1)) :=
      hcap.tsum_le_tsum hterm hfull
    _ = 1 / (1 - p) := geometric_probe_mean p hp₀ hp₁

/-- Restoring the positive inverse-binomial scale in the exact capped mean. -/
theorem geometric_capped_scaled_mean (p β : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) =
      ∑ k ∈ Finset.range K, p^(k + 1) / (β * ((k : ℝ) + 1)) := by
  have hterms :
      (fun n : ℕ => (1 - p) * p^n * (cappedHarmonicStat K n / β)) =
      (fun n : ℕ => (1 / β) * ((1 - p) * p^n * cappedHarmonicStat K n)) := by
    funext n
    ring
  rw [hterms, tsum_mul_left, geometric_capped_harmonic_mean p K hp₀ hp₁,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The truncation bias is exactly the omitted tail of the logarithm series. -/
theorem geometric_capped_bias_exact (p β : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    -Real.log (1 - p) / β -
      (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) =
        ∑' n : ℕ, p^(K + 1 + n) / (β * ((K + 1 + n : ℕ) : ℝ)) := by
  have hpabs : |p| < 1 := by rw [abs_of_nonneg hp₀]; exact hp₁
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hpabs
  have hsplit := hlog.summable.sum_add_tsum_nat_add K
  rw [hlog.tsum_eq] at hsplit
  have htail :
      (∑' n : ℕ, p^(K + 1 + n) / (β * ((K + 1 + n : ℕ) : ℝ))) =
        (1 / β) *
          (∑' n : ℕ, p^((n + K) + 1) / (((n + K : ℕ) : ℝ) + 1)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hidx : K + 1 + n = (n + K) + 1 := by omega
    rw [hidx]
    have hden : (((n + K) + 1 : ℕ) : ℝ) = (((n + K : ℕ) : ℝ) + 1) := by
      push_cast
      ring
    rw [hden]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [geometric_capped_scaled_mean p β K hp₀ hp₁, htail]
  have hfinite :
      (∑ k ∈ Finset.range K, p^(k + 1) / (β * ((k : ℝ) + 1))) =
        (1 / β) * (∑ k ∈ Finset.range K, p^(k + 1) / ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hfinite]
  rw [← hsplit]
  ring

/-- The exact capped bias is nonnegative and obeys the geometric-tail bound. -/
theorem geometric_capped_bias_bound (p β : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hβ : 0 < β) :
    0 ≤ -Real.log (1 - p) / β -
        (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ∧
      -Real.log (1 - p) / β -
        (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ≤
          p^(K + 1) / (β * (K + 1) * (1 - p)) := by
  rw [geometric_capped_bias_exact p β K hp₀ hp₁]
  constructor
  · exact tsum_nonneg (fun n => by positivity)
  · simpa only [Nat.cast_add, Nat.cast_one] using
      (BinaryStatistics.harmonic_tail_bound K p β hp₀ hp₁ hβ)

/-- A common upper mark probability `ρ` controls the capped bias. -/
theorem geometric_capped_bias_bound_rho (p ρ β : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hpρ : p ≤ ρ) (hρ₁ : ρ < 1) (hβ : 0 < β) :
    0 ≤ -Real.log (1 - p) / β -
        (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ∧
      -Real.log (1 - p) / β -
        (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ≤
          ρ^(K + 1) / (β * (K + 1) * (1 - ρ)) := by
  have hp₁ : p < 1 := lt_of_le_of_lt hpρ hρ₁
  have hρ₀ : 0 ≤ ρ := hp₀.trans hpρ
  have hbase := geometric_capped_bias_bound p β K hp₀ hp₁ hβ
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  have hpow : p^(K + 1) ≤ ρ^(K + 1) :=
    pow_le_pow_left₀ hp₀ hpρ _
  have hcross : p^(K + 1) * (1 - ρ) ≤ ρ^(K + 1) * (1 - p) := by
    calc
      p^(K + 1) * (1 - ρ) ≤ ρ^(K + 1) * (1 - ρ) :=
        mul_le_mul_of_nonneg_right hpow (by linarith)
      _ ≤ ρ^(K + 1) * (1 - p) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ₀ _)
  have hβK : 0 < β * ((K : ℝ) + 1) := mul_pos hβ (by positivity)
  apply (div_le_div_iff₀
    (mul_pos hβK (by linarith : 0 < 1 - p))
    (mul_pos hβK (by linarith : 0 < 1 - ρ))).2
  have hscaled := mul_le_mul_of_nonneg_left hcross (le_of_lt hβK)
  nlinarith

/-- The deadline-limited decoder's bias and expected probe count under
`p=1-exp(-βq)` and `ρ=1-exp(-βQ)`. -/
theorem deadline_limited_bias_and_probes (β p q Q : ℝ) (K : ℕ)
    (hβ : 0 < β) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hp : p = 1 - Real.exp (-β * q)) :
    0 ≤ q -
        (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ∧
      q - (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ≤
        (1 - Real.exp (-β * Q))^(K + 1) /
          (β * (K + 1) * (1 - (1 - Real.exp (-β * Q)))) ∧
      (∑' n : ℕ, (1 - p) * p^n * cappedProbeCount K n) ≤
        Real.exp (β * q) := by
  let ρ : ℝ := 1 - Real.exp (-β * Q)
  have hp₀ : 0 ≤ p := by
    rw [hp]
    have hq : -β * q ≤ 0 := by nlinarith [mul_nonneg (le_of_lt hβ) hq₀]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr hq)
  have hρ₁ : ρ < 1 := by dsimp [ρ]; linarith [Real.exp_pos (-β * Q)]
  have hpρ : p ≤ ρ := by
    have hq : -β * Q ≤ -β * q := by
      nlinarith [mul_nonneg (le_of_lt hβ) (sub_nonneg.mpr hqQ)]
    have hexp := Real.exp_le_exp.mpr hq
    dsimp [ρ]
    rw [hp]
    linarith
  have hp₁ : p < 1 := lt_of_le_of_lt hpρ hρ₁
  have hqlog : -Real.log (1 - p) / β = q := by
    have hsurvival : 1 - p = Real.exp (-β * q) := by rw [hp]; ring
    rw [hsurvival, Real.log_exp]
    field_simp
  have hb := geometric_capped_bias_bound_rho p ρ β K hp₀ hpρ hρ₁ hβ
  rw [hqlog] at hb
  refine ⟨hb.1, ?_, ?_⟩
  · simpa [ρ] using hb.2
  · calc
      (∑' n : ℕ, (1 - p) * p^n * cappedProbeCount K n) ≤
          1 / (1 - p) := geometric_capped_probe_mean_le p K hp₀ hp₁
      _ = Real.exp (β * q) := by
        have hsurvival : 1 - p = Real.exp (-β * q) := by rw [hp]; ring
        rw [hsurvival, show -β * q = -(β * q) by ring, Real.exp_neg]
        simp

private theorem weighted_centered_square_summable (w x : ℕ → ℝ) (c : ℝ)
    (hW : Summable w) (hWX : Summable (fun n => w n * x n))
    (hWX2 : Summable (fun n => w n * x n^2)) :
    Summable (fun n => w n * (x n - c)^2) := by
  have h := (hWX2.add (hWX.mul_left (-2 * c))).add (hW.mul_left (c^2))
  have hfun :
      (fun n => w n * (x n - c)^2) =
        (fun n => (w n * x n^2 + (-2 * c) * (w n * x n)) + c^2 * w n) := by
    funext n
    ring
  rw [hfun]
  exact h

private theorem weighted_centered_square_eq (w x : ℕ → ℝ) (c : ℝ)
    (hW : Summable w) (hWX : Summable (fun n => w n * x n))
    (hWX2 : Summable (fun n => w n * x n^2))
    (hMass : (∑' n : ℕ, w n) = 1) :
    (∑' n : ℕ, w n * (x n - c)^2) =
      (∑' n : ℕ, w n * x n^2) -
        2 * c * (∑' n : ℕ, w n * x n) + c^2 := by
  calc
    (∑' n : ℕ, w n * (x n - c)^2) =
        (∑' n : ℕ, ((w n * x n^2 + (-2 * c) * (w n * x n)) + c^2 * w n)) := by
      apply tsum_congr
      intro n
      ring
    _ = (∑' n : ℕ, w n * x n^2) +
          (-2 * c) * (∑' n : ℕ, w n * x n) +
          c^2 * (∑' n : ℕ, w n) := by
      rw [(hWX2.add (hWX.mul_left (-2 * c))).tsum_add (hW.mul_left (c^2))]
      rw [hWX2.tsum_add (hWX.mul_left (-2 * c))]
      simp only [tsum_mul_left]
    _ = (∑' n : ℕ, w n * x n^2) -
          2 * c * (∑' n : ℕ, w n * x n) + c^2 := by
      rw [hMass]
      ring

private theorem min_sub_min_sq_le (a b c : ℝ) :
    (min a c - min b c)^2 ≤ (a - b)^2 := by
  rcases le_total a c with hac | hca
  · rcases le_total b c with hbc | hcb
    · rw [min_eq_left hac, min_eq_left hbc]
    · rw [min_eq_left hac, min_eq_right hcb]
      have h₀ : 0 ≤ c - a := sub_nonneg.mpr hac
      have h₁ : c - a ≤ b - a := sub_le_sub_right hcb a
      have hsq := pow_le_pow_left₀ h₀ h₁ 2
      nlinarith
  · rcases le_total b c with hbc | hcb
    · rw [min_eq_right hca, min_eq_left hbc]
      have h₀ : 0 ≤ c - b := sub_nonneg.mpr hbc
      have h₁ : c - b ≤ a - b := sub_le_sub_right hca b
      exact pow_le_pow_left₀ h₀ h₁ 2
    · rw [min_eq_right hca, min_eq_right hcb]
      nlinarith [sq_nonneg (a - b)]

/-- Centered-square proof that upper clipping cannot increase variance. -/
private theorem weighted_variance_min_le (w x : ℕ → ℝ) (C : ℝ)
    (hW : Summable w) (hWX : Summable (fun n => w n * x n))
    (hWX2 : Summable (fun n => w n * x n^2))
    (hMass : (∑' n : ℕ, w n) = 1)
    (hw₀ : ∀ n, 0 ≤ w n) (hx₀ : ∀ n, 0 ≤ x n) (hC₀ : 0 ≤ C) :
    (∑' n : ℕ, w n * (min (x n) C)^2) -
        (∑' n : ℕ, w n * min (x n) C)^2 ≤
      (∑' n : ℕ, w n * (x n)^2) -
        (∑' n : ℕ, w n * x n)^2 := by
  let y : ℕ → ℝ := fun n => min (x n) C
  have hy₀ (n : ℕ) : 0 ≤ y n := le_min (hx₀ n) hC₀
  have hyx (n : ℕ) : y n ≤ x n := min_le_left _ _
  have hY : Summable (fun n => w n * y n) := by
    apply Summable.of_nonneg_of_le
    · intro n
      exact mul_nonneg (hw₀ n) (hy₀ n)
    · intro n
      exact mul_le_mul_of_nonneg_left (hyx n) (hw₀ n)
    · exact hWX
  have hY2 : Summable (fun n => w n * (y n)^2) := by
    apply Summable.of_nonneg_of_le
    · intro n
      exact mul_nonneg (hw₀ n) (sq_nonneg _)
    · intro n
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hy₀ n) (hyx n) 2) (hw₀ n)
    · exact hWX2
  let μx : ℝ := ∑' n : ℕ, w n * x n
  let μy : ℝ := ∑' n : ℕ, w n * y n
  let c : ℝ := min μx C
  have hcenterX := weighted_centered_square_summable w x μx hW hWX hWX2
  have hcenterY := weighted_centered_square_summable w y c hW hY hY2
  have hterm (n : ℕ) :
      w n * (y n - c)^2 ≤ w n * (x n - μx)^2 := by
    exact mul_le_mul_of_nonneg_left (min_sub_min_sq_le (x n) μx C) (hw₀ n)
  have hcenterle :
      (∑' n : ℕ, w n * (y n - c)^2) ≤
        (∑' n : ℕ, w n * (x n - μx)^2) :=
    hcenterY.tsum_le_tsum hterm hcenterX
  change (∑' n : ℕ, w n * (y n)^2) - μy^2 ≤
    (∑' n : ℕ, w n * (x n)^2) - μx^2
  calc
    (∑' n : ℕ, w n * (y n)^2) - μy^2 ≤
        (∑' n : ℕ, w n * (y n - c)^2) := by
      rw [weighted_centered_square_eq w y c hW hY hY2 hMass]
      dsimp [μy]
      nlinarith [sq_nonneg ((∑' n : ℕ, w n * y n) - c)]
    _ ≤ (∑' n : ℕ, w n * (x n - μx)^2) := hcenterle
    _ = (∑' n : ℕ, w n * (x n)^2) - μx^2 := by
      rw [weighted_centered_square_eq w x μx hW hWX hWX2 hMass]
      dsimp [μx]
      ring

theorem harmonicReal_mono {n m : ℕ} (h : n ≤ m) :
    harmonicReal n ≤ harmonicReal m := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      rw [harmonicReal_succ]
      linarith [show 0 ≤ 1 / ((m : ℝ) + 1) by positivity]

theorem cappedHarmonicStat_eq_min (K n : ℕ) :
    cappedHarmonicStat K n = min (harmonicReal n) (harmonicReal K) := by
  by_cases h : n ≤ K
  · simp [cappedHarmonicStat, Nat.min_eq_left h, min_eq_left (harmonicReal_mono h)]
  · have hk : K ≤ n := Nat.le_of_not_ge h
    simp [cappedHarmonicStat, Nat.min_eq_right hk, min_eq_right (harmonicReal_mono hk)]

private theorem summable_geometric_weight_harmonic (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun n : ℕ => (1 - p) * p^n * harmonicReal n) := by
  have hpabs : ‖p‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have hbound : Summable (fun n : ℕ => (n : ℝ) * p^n) := by
    simpa [mul_comm] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hpabs)
  have hinner : Summable (fun n : ℕ => p^n * harmonicReal n) := by
    apply Summable.of_nonneg_of_le
    · intro n
      exact mul_nonneg (pow_nonneg hp₀ _) (harmonicReal_nonneg n)
    · intro n
      exact mul_le_mul_of_nonneg_left (harmonicReal_le_nat n) (pow_nonneg hp₀ _)
    · simpa [mul_comm] using hbound
  have h := hinner.mul_left (1 - p)
  simpa [mul_assoc] using h

private theorem summable_geometric_weight_harmonic_sq (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun n : ℕ => (1 - p) * p^n * harmonicReal n^2) := by
  have hpabs : ‖p‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have hbound : Summable (fun n : ℕ => (n : ℝ)^2 * p^n) :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hpabs
  have hinner : Summable (fun n : ℕ => p^n * harmonicReal n^2) := by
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
  have h := hinner.mul_left (1 - p)
  simpa [mul_assoc] using h

/-- The unscaled capped harmonic statistic has variance at most `Li₂(p)`. -/
theorem geometric_capped_harmonic_variance_le_li2 (p : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n)^2) -
      (∑' n : ℕ, (1 - p) * p^n * cappedHarmonicStat K n)^2 ≤
        li2Series p := by
  let w : ℕ → ℝ := fun n => (1 - p) * p^n
  have hW : Summable w := by
    simpa [w] using (summable_geometric_of_lt_one hp₀ hp₁).mul_left (1 - p)
  have hWX : Summable (fun n => w n * harmonicReal n) := by
    simpa [w, mul_assoc] using summable_geometric_weight_harmonic p hp₀ hp₁
  have hWX2 : Summable (fun n => w n * harmonicReal n^2) := by
    simpa [w, mul_assoc] using summable_geometric_weight_harmonic_sq p hp₀ hp₁
  have hmass : (∑' n : ℕ, w n) = 1 :=
    geometric_run_mass_one p hp₀ hp₁
  have hw₀ (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt hp₁)) (pow_nonneg hp₀ _)
  have hvar := weighted_variance_min_le w harmonicReal (harmonicReal K)
    hW hWX hWX2 hmass hw₀ harmonicReal_nonneg (harmonicReal_nonneg K)
  have hfull := geometric_harmonic_variance p hp₀ hp₁
  simpa [w, cappedHarmonicStat_eq_min, hfull] using hvar

/-- The deadline-limited harmonic estimator retains the uniform Basel
variance bound, independently of the deadline `K`. -/
theorem geometric_capped_scaled_harmonic_variance_le (p β : ℝ) (K : ℕ)
    (hp₀ : 0 ≤ p) (hp₁ : p < 1) (hβ : 0 < β) :
    (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)^2) -
      (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β))^2 ≤
        Real.pi^2 / (6 * β^2) := by
  have hmean :
      (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) =
        (1 / β) * (∑' n : ℕ, (1 - p) * p^n * cappedHarmonicStat K n) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    ring
  have hsecond :
      (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)^2) =
        (1 / β^2) *
          (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n)^2) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    field_simp
  have hβsq : 0 ≤ β^2 := sq_nonneg β
  have hvar := div_le_div_of_nonneg_right
    (geometric_capped_harmonic_variance_le_li2 p K hp₀ hp₁) hβsq
  have hbasel := div_le_div_of_nonneg_right
    (li2_le_pi_sq_div_six p hp₀ hp₁) hβsq
  calc
    (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)^2) -
        (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β))^2 =
      ((∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n)^2) -
        (∑' n : ℕ, (1 - p) * p^n * cappedHarmonicStat K n)^2) / β^2 := by
          rw [hmean, hsecond]
          have hβne : β ≠ 0 := ne_of_gt hβ
          field_simp
    _ ≤ li2Series p / β^2 := hvar
    _ ≤ (Real.pi^2 / 6) / β^2 := hbasel
    _ = Real.pi^2 / (6 * β^2) := by
      have hβne : β ≠ 0 := ne_of_gt hβ
      field_simp

/-- Proposition `prop:truncate`: exact assumptions and all three displayed
claims for the deadline-limited inverse-binomial decoder. -/
theorem deadline_limited_decoder (β p q Q : ℝ) (K : ℕ)
    (_hK : 1 ≤ K) (hβ : 0 < β) (hq₀ : 0 ≤ q) (hqQ : q ≤ Q)
    (hp : p = 1 - Real.exp (-β * q)) :
    (0 ≤ q -
        (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ∧
      q - (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)) ≤
        (1 - Real.exp (-β * Q))^(K + 1) /
          (β * (K + 1) * (1 - (1 - Real.exp (-β * Q))))) ∧
    ((∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β)^2) -
      (∑' n : ℕ, (1 - p) * p^n * (cappedHarmonicStat K n / β))^2 ≤
        Real.pi^2 / (6 * β^2)) ∧
    ((∑' n : ℕ, (1 - p) * p^n * cappedProbeCount K n) ≤
      Real.exp (β * q)) := by
  have hp₀ : 0 ≤ p := by
    rw [hp]
    have hq : -β * q ≤ 0 := by nlinarith [mul_nonneg (le_of_lt hβ) hq₀]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr hq)
  have hp₁ : p < 1 := by rw [hp]; linarith [Real.exp_pos (-β * q)]
  have hb := deadline_limited_bias_and_probes β p q Q K hβ hq₀ hqQ hp
  exact ⟨⟨hb.1, hb.2.1⟩,
    geometric_capped_scaled_harmonic_variance_le p β K hp₀ hp₁ hβ,
    hb.2.2⟩


end IndirectMultipliers
