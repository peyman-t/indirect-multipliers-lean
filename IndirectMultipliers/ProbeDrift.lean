import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import IndirectMultipliers.BinaryStatistics

/-!
Finite algebra behind the manuscript's capped harmonic decoder drift bound.
-/

namespace IndirectMultipliers

def driftSeries (ρ : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ρ ^ j * ((j : ℝ) + 2)

private theorem driftSeries_succ (ρ : ℝ) (K : ℕ) :
    driftSeries ρ (K + 1) = driftSeries ρ K + ρ ^ K * ((K : ℝ) + 2) := by
  simp [driftSeries, Finset.sum_range_succ]

/-- Retaining the probe cap gives a bound independent of the marking scale. -/
theorem drift_series_cap_bound (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (K : ℕ) : driftSeries ρ K ≤ (K : ℝ) * (K + 3) / 2 := by
  induction K with
  | zero => simp [driftSeries]
  | succ K ih =>
      rw [driftSeries_succ]
      have hpow : ρ ^ K ≤ 1 := pow_le_one₀ hρ₀ hρ₁
      have hterm := mul_le_mul_of_nonneg_right hpow
        (show (0 : ℝ) ≤ (K : ℝ) + 2 by positivity)
      push_cast
      linarith

/-- Exact finite geometric derivative identity. -/
private theorem driftSeries_identity (ρ : ℝ) (K : ℕ) :
    (1 - ρ)^2 * driftSeries ρ K +
      ρ^K * (((K : ℝ) + 2) - ((K : ℝ) + 1) * ρ) = 2 - ρ := by
  induction K with
  | zero => simp [driftSeries]
  | succ K ih =>
      rw [driftSeries_succ, pow_succ]
      calc
        (1 - ρ)^2 * (driftSeries ρ K + ρ ^ K * ((K : ℝ) + 2)) +
            ρ ^ K * ρ * (((↑(K + 1) : ℝ) + 2) -
              ((↑(K + 1) : ℝ) + 1) * ρ) =
          (1 - ρ)^2 * driftSeries ρ K +
            ρ^K * (((K : ℝ) + 2) - ((K : ℝ) + 1) * ρ) := by
               push_cast
               ring
        _ = 2 - ρ := ih

/-- The finite drift series is uniformly bounded by its infinite geometric
limit, without invoking an infinite sum. -/
theorem drift_series_bound (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (K : ℕ) :
    driftSeries ρ K ≤ (2 - ρ) / (1 - ρ)^2 := by
  have hden : 0 < (1 - ρ)^2 := sq_pos_of_pos (sub_pos.mpr hρ₁)
  have hρle : ρ ≤ 1 := le_of_lt hρ₁
  have hmul := mul_le_mul_of_nonneg_left hρle
    (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity)
  have hrem : 0 ≤ ρ^K * (((K : ℝ) + 2) - ((K : ℝ) + 1) * ρ) := by
    apply mul_nonneg (pow_nonneg hρ₀ _)
    nlinarith
  apply (le_div_iff₀ hden).2
  nlinarith [driftSeries_identity ρ K]

def survival (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, p j

private theorem survival_succ (p : ℕ → ℝ) (k : ℕ) :
    survival p (k + 1) = survival p k * p k := by
  simp [survival, Finset.prod_range_succ]

private theorem survival_le_geometric (ρ : ℝ) (p : ℕ → ℝ)
    (hρ : 0 ≤ ρ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ) (k : ℕ) :
    0 ≤ survival p k ∧ survival p k ≤ ρ ^ k := by
  induction k with
  | zero => simp [survival]
  | succ k ih =>
      rw [survival_succ, pow_succ]
      constructor
      · exact mul_nonneg ih.1 (hp k).1
      · exact (mul_le_mul_of_nonneg_right ih.2 (hp k).1).trans
          (mul_le_mul_of_nonneg_left (hp k).2 (pow_nonneg hρ _))

private theorem geometric_partial_identity (ρ : ℝ) (K : ℕ) :
    (1 - ρ) * (∑ j ∈ Finset.range K, ρ ^ j) + ρ ^ K = 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, pow_succ]
      calc
        (1 - ρ) * ((∑ j ∈ Finset.range K, ρ ^ j) + ρ ^ K) +
            ρ ^ K * ρ =
          (1 - ρ) * (∑ j ∈ Finset.range K, ρ ^ j) + ρ ^ K := by ring
        _ = 1 := ih

/-- Conditional survival gives the expected number of capped probes via the
tail-sum identity. This proves the theorem's `1/(1-ρ)` probe-count bound for
that tail-sum expression. -/
theorem capped_probe_count_bound (ρ : ℝ) (p : ℕ → ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ) (K : ℕ) :
    (∑ j ∈ Finset.range K, survival p j) ≤ 1 / (1 - ρ) := by
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ₁
  calc
    (∑ j ∈ Finset.range K, survival p j) ≤
        ∑ j ∈ Finset.range K, ρ ^ j := by
      apply Finset.sum_le_sum
      intro j _
      exact (survival_le_geometric ρ p hρ₀ hp j).2
    _ ≤ 1 / (1 - ρ) := by
      apply (le_div_iff₀ hden).2
      have hge := geometric_partial_identity ρ K
      have hpownonneg := pow_nonneg hρ₀ K
      nlinarith

/-- Telescoping-product estimate in Theorem `thm:drift`, with zero-based probe
indices. Probe `j` has the manuscript's conditional mark probability `p_(j+1)`.
-/
theorem survival_product_drift_bound (β v ρ p₀ : ℝ)
    (p : ℕ → ℝ) (hβ : 0 ≤ β) (hv : 0 ≤ v) (hρ : 0 ≤ ρ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * v * ((j : ℝ) + 1))
    (k : ℕ) :
    |survival p (k + 1) - p₀ ^ (k + 1)| ≤
      β * v * ρ ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2) := by
  induction k with
  | zero =>
      simpa [survival] using hδ 0
  | succ k ih =>
      have hpk := hp (k + 1)
      have hp₀pow : p₀ ^ (k + 1) ≤ ρ ^ (k + 1) :=
        pow_le_pow_left₀ hp₀.1 hp₀.2 _
      have hrec : survival p (k + 2) - p₀ ^ (k + 2) =
          (survival p (k + 1) - p₀ ^ (k + 1)) * p (k + 1) +
            p₀ ^ (k + 1) * (p (k + 1) - p₀) := by
        rw [survival_succ, pow_succ]
        ring
      have htri :
          |survival p (k + 2) - p₀ ^ (k + 2)| ≤
            |survival p (k + 1) - p₀ ^ (k + 1)| * p (k + 1) +
              p₀ ^ (k + 1) * |p (k + 1) - p₀| := by
        rw [hrec]
        simpa [abs_mul, abs_of_nonneg hpk.1,
          abs_of_nonneg (pow_nonneg hp₀.1 _)] using
          (abs_add_le
            ((survival p (k + 1) - p₀ ^ (k + 1)) * p (k + 1))
            (p₀ ^ (k + 1) * (p (k + 1) - p₀)))
      have hterm₁ :
          |survival p (k + 1) - p₀ ^ (k + 1)| * p (k + 1) ≤
            (β * v * ρ ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2)) * ρ := by
        calc
          _ ≤ (β * v * ρ ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2)) *
                p (k + 1) := mul_le_mul_of_nonneg_right ih hpk.1
          _ ≤ (β * v * ρ ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2)) *
                ρ := mul_le_mul_of_nonneg_left hpk.2 (by positivity)
      have hterm₂ :
          p₀ ^ (k + 1) * |p (k + 1) - p₀| ≤
            ρ ^ (k + 1) * (β * v * (((↑(k + 1) : ℝ)) + 1)) := by
        calc
          _ ≤ ρ ^ (k + 1) * |p (k + 1) - p₀| :=
            mul_le_mul_of_nonneg_right hp₀pow (abs_nonneg _)
          _ ≤ ρ ^ (k + 1) * (β * v * (((↑(k + 1) : ℝ)) + 1)) :=
            mul_le_mul_of_nonneg_left (hδ (k + 1)) (pow_nonneg hρ _)
      calc
        |survival p (Nat.succ k + 1) - p₀ ^ (Nat.succ k + 1)| ≤
            (β * v * ρ ^ k * (((k : ℝ) + 1) * ((k : ℝ) + 2) / 2)) * ρ +
              ρ ^ (k + 1) * (β * v * (((k : ℝ) + 1) + 1)) := by
                convert le_trans htri (add_le_add hterm₁ hterm₂) using 1;
                  norm_num [Nat.cast_add]
        _ = β * v * ρ ^ (Nat.succ k) *
              (((↑(Nat.succ k) : ℝ) + 1) * ((↑(Nat.succ k) : ℝ) + 2) / 2) := by
            rw [pow_succ]
            push_cast
            ring

noncomputable def cappedHarmonic (β : ℝ) (p : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K,
    survival p (j + 1) / (β * ((j : ℝ) + 1))

noncomputable def stationaryHarmonic (β p₀ : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K,
    p₀ ^ (j + 1) / (β * ((j : ℝ) + 1))

private theorem cappedHarmonic_succ (β : ℝ) (p : ℕ → ℝ) (K : ℕ) :
    cappedHarmonic β p (K + 1) = cappedHarmonic β p K +
      survival p (K + 1) / (β * ((K : ℝ) + 1)) := by
  simp [cappedHarmonic, Finset.sum_range_succ]

private theorem stationaryHarmonic_succ (β p₀ : ℝ) (K : ℕ) :
    stationaryHarmonic β p₀ (K + 1) = stationaryHarmonic β p₀ K +
      p₀ ^ (K + 1) / (β * ((K : ℝ) + 1)) := by
  simp [stationaryHarmonic, Finset.sum_range_succ]

/-- The stationary truncation error from the inverse-binomial proposition,
using its log-power-series identity as a `HasSum` hypothesis. -/
theorem stationary_harmonic_truncation (β p₀ ρ q₀ : ℝ) (K : ℕ)
    (hβ : 0 < β) (hp₀ : 0 ≤ p₀) (hpρ : p₀ ≤ ρ)
    (hρ₁ : ρ < 1)
    (hseries : HasSum
      (fun n : ℕ => p₀ ^ (n + 1) / (β * ((n : ℝ) + 1))) q₀) :
    |stationaryHarmonic β p₀ K - q₀| ≤
      ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) := by
  let tail : ℝ := ∑' n : ℕ,
    p₀ ^ (K + 1 + n) / (β * ((K + 1 + n : ℕ) : ℝ))
  have hsplit := Summable.sum_add_tsum_nat_add K hseries.summable
  rw [hseries.tsum_eq] at hsplit
  have htail_eq : tail =
      ∑' i : ℕ, p₀ ^ (i + K + 1) / (β * (((i + K : ℕ) : ℝ) + 1)) := by
    dsimp [tail]
    apply tsum_congr
    intro n
    push_cast
    ring
  have hsum : stationaryHarmonic β p₀ K + tail = q₀ := by
    change (∑ j ∈ Finset.range K,
      p₀ ^ (j + 1) / (β * ((j : ℝ) + 1))) + tail = q₀
    rw [htail_eq]
    exact hsplit
  have htailnonneg : 0 ≤ tail := by
    dsimp [tail]
    apply tsum_nonneg
    intro n
    positivity
  have htail := IndirectMultipliers.BinaryStatistics.harmonic_tail_bound
    K p₀ β hp₀ (lt_of_le_of_lt hpρ hρ₁) hβ
  have hpow : p₀ ^ (K + 1) ≤ ρ ^ (K + 1) :=
    pow_le_pow_left₀ hp₀ hpρ _
  have hp₀lt : p₀ < 1 := lt_of_le_of_lt hpρ hρ₁
  have hden₀ : 0 < β * ((K : ℝ) + 1) * (1 - p₀) :=
    mul_pos (mul_pos hβ (by positivity)) (sub_pos.mpr hp₀lt)
  have hdenρ : 0 < β * ((K : ℝ) + 1) * (1 - ρ) :=
    mul_pos (mul_pos hβ (by positivity)) (sub_pos.mpr hρ₁)
  have hdenle : β * ((K : ℝ) + 1) * (1 - ρ) ≤
      β * ((K : ℝ) + 1) * (1 - p₀) := by
    have hbase : 1 - ρ ≤ 1 - p₀ := by linarith
    exact mul_le_mul_of_nonneg_left hbase (by positivity)
  have htailfinal : tail ≤
      ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) := by
    calc
      tail ≤ p₀ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - p₀)) := by
        simpa [tail, Nat.cast_add, Nat.cast_one] using htail
      _ ≤ p₀ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) :=
        div_le_div_of_nonneg_left (pow_nonneg hp₀ _) hdenρ hdenle
      _ ≤ ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) :=
        div_le_div_of_nonneg_right hpow (le_of_lt hdenρ)
  have hdiff : stationaryHarmonic β p₀ K - q₀ = -tail := by
    linarith [hsum]
  rw [hdiff, abs_neg, abs_of_nonneg htailnonneg]
  exact htailfinal

/-- Finite capped harmonic estimate: drift changes its conditional mean by at
most `v/2` times the geometric derivative sum. -/
theorem capped_harmonic_drift_finite (β v ρ p₀ : ℝ)
    (p : ℕ → ℝ) (hβ : 0 < β) (hv : 0 ≤ v) (hρ : 0 ≤ ρ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * v * ((j : ℝ) + 1))
    (K : ℕ) :
    |cappedHarmonic β p K - stationaryHarmonic β p₀ K| ≤
      v / 2 * driftSeries ρ K := by
  induction K with
  | zero => simp [cappedHarmonic, stationaryHarmonic, driftSeries]
  | succ K ih =>
      have hden : 0 < β * ((K : ℝ) + 1) :=
        mul_pos hβ (by positivity)
      have hprod := survival_product_drift_bound β v ρ p₀ p
        (le_of_lt hβ) hv hρ hp₀ hp hδ K
      have hterm :
          |survival p (K + 1) / (β * ((K : ℝ) + 1)) -
            p₀ ^ (K + 1) / (β * ((K : ℝ) + 1))| ≤
            v * ρ ^ K * (((K : ℝ) + 2) / 2) := by
        calc
          _ = |survival p (K + 1) - p₀ ^ (K + 1)| /
                (β * ((K : ℝ) + 1)) := by
                  rw [← sub_div, abs_div, abs_of_pos hden]
          _ ≤ (β * v * ρ ^ K *
                (((K : ℝ) + 1) * ((K : ℝ) + 2) / 2)) /
                (β * ((K : ℝ) + 1)) :=
                  div_le_div_of_nonneg_right hprod (le_of_lt hden)
          _ = v * ρ ^ K * (((K : ℝ) + 2) / 2) := by
                have hK : (K : ℝ) + 1 ≠ 0 := by positivity
                field_simp
                ring
      calc
        |cappedHarmonic β p (K + 1) -
          stationaryHarmonic β p₀ (K + 1)| =
          |(cappedHarmonic β p K - stationaryHarmonic β p₀ K) +
            (survival p (K + 1) / (β * ((K : ℝ) + 1)) -
              p₀ ^ (K + 1) / (β * ((K : ℝ) + 1)))| := by
                 rw [cappedHarmonic_succ, stationaryHarmonic_succ]
                 ring_nf
        _ ≤ |cappedHarmonic β p K - stationaryHarmonic β p₀ K| +
              |survival p (K + 1) / (β * ((K : ℝ) + 1)) -
                p₀ ^ (K + 1) / (β * ((K : ℝ) + 1))| := abs_add_le _ _
        _ ≤ v / 2 * driftSeries ρ K +
              v * ρ ^ K * (((K : ℝ) + 2) / 2) := add_le_add ih hterm
        _ = v / 2 * driftSeries ρ (K + 1) := by
              rw [driftSeries_succ]
              ring

/-- The drift theorem's capped harmonic bias inequality, conditional on the
stationary truncation estimate proved in the preceding manuscript proposition.
The input sequence consists of conditional mark probabilities after all
previous probes in the run were marks. -/
theorem capped_harmonic_drift_bias (β v ρ p₀ q₀ bK : ℝ)
    (p : ℕ → ℝ) (K : ℕ)
    (hβ : 0 < β) (hv : 0 ≤ v) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * v * ((j : ℝ) + 1))
    (htrunc : |stationaryHarmonic β p₀ K - q₀| ≤ bK) :
    |cappedHarmonic β p K - q₀| ≤
      bK + v * min ((K : ℝ) * (K + 3) / 4) ((2 - ρ) / (2 * (1 - ρ)^2)) := by
  have hfinite := capped_harmonic_drift_finite β v ρ p₀ p
    hβ hv hρ₀ hp₀ hp hδ K
  have hcoeff : driftSeries ρ K / 2 ≤
      min ((K : ℝ) * (K + 3) / 4) ((2 - ρ) / (2 * (1 - ρ)^2)) := by
    apply le_min
    · linarith [drift_series_cap_bound ρ hρ₀ hρ₁.le K]
    · calc
        _ ≤ ((2 - ρ) / (1 - ρ)^2) / 2 :=
          div_le_div_of_nonneg_right (drift_series_bound ρ hρ₀ hρ₁ K) (by norm_num)
        _ = _ := by rw [div_div, mul_comm ((1 - ρ)^2) 2]
  calc
    |cappedHarmonic β p K - q₀| =
        |(cappedHarmonic β p K - stationaryHarmonic β p₀ K) +
           (stationaryHarmonic β p₀ K - q₀)| := by ring_nf
    _ ≤ |cappedHarmonic β p K - stationaryHarmonic β p₀ K| +
          |stationaryHarmonic β p₀ K - q₀| := abs_add_le _ _
    _ ≤ v / 2 * driftSeries ρ K + bK := add_le_add hfinite htrunc
    _ = bK + v * (driftSeries ρ K / 2) := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hcoeff hv) _

/-- The manuscript's explicit capped drift-bias bound, using the stationary
harmonic series identity. -/
theorem capped_harmonic_drift_bias_explicit (β v ρ p₀ q₀ : ℝ)
    (p : ℕ → ℝ) (K : ℕ)
    (hβ : 0 < β) (hv : 0 ≤ v) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * v * ((j : ℝ) + 1))
    (hseries : HasSum
      (fun n : ℕ => p₀ ^ (n + 1) / (β * ((n : ℝ) + 1))) q₀) :
    |cappedHarmonic β p K - q₀| ≤
      ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) +
        v * min ((K : ℝ) * (K + 3) / 4) ((2 - ρ) / (2 * (1 - ρ)^2)) := by
  have htrunc := stationary_harmonic_truncation β p₀ ρ q₀ K
    hβ hp₀.1 hp₀.2 hρ₁ hseries
  exact capped_harmonic_drift_bias β v ρ p₀ q₀
    (ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)))
    p K hβ hv hρ₀ hρ₁ hp₀ hp hδ htrunc

/-- The harmonic series sums to the price when the zero-mark survival is
`exp (-β q₀)`. -/
theorem harmonic_hasSum_of_exponential_marking (β ρ p₀ q₀ : ℝ)
    (hβ : 0 < β) (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ) (hρ : ρ < 1)
    (hrelation : p₀ = 1 - Real.exp (-β * q₀)) :
    HasSum (fun n : ℕ => p₀ ^ (n + 1) / (β * ((n : ℝ) + 1))) q₀ := by
  have hpabs : |p₀| < 1 := by
    rw [abs_of_nonneg hp₀.1]
    exact lt_of_le_of_lt hp₀.2 hρ
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one hpabs
  have hscaled := hlog.mul_left (1 / β)
  have hterm :
      (fun n : ℕ => (1 / β) * (p₀ ^ (n + 1) / ((n : ℝ) + 1))) =
        (fun n : ℕ => p₀ ^ (n + 1) / (β * ((n : ℝ) + 1))) := by
    funext n
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hsurvival : 1 - p₀ = Real.exp (-β * q₀) := by
    rw [hrelation]
    ring
  have hvalue : (1 / β) * (-Real.log (1 - p₀)) = q₀ := by
    rw [hsurvival, Real.log_exp]
    have hβne : β ≠ 0 := ne_of_gt hβ
    field_simp
  rw [hterm, hvalue] at hscaled
  exact hscaled

/-- The first displayed bound of `thm:drift` with the paper's exact binary
marking parameterization and explicit truncation constant. -/
theorem capped_harmonic_drift_binary (β v ρ p₀ q₀ : ℝ)
    (p : ℕ → ℝ) (K : ℕ)
    (hβ : 0 < β) (hv : 0 ≤ v) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * v * ((j : ℝ) + 1))
    (hrelation : p₀ = 1 - Real.exp (-β * q₀)) :
    |cappedHarmonic β p K - q₀| ≤
      ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) +
        v * min ((K : ℝ) * (K + 3) / 4) ((2 - ρ) / (2 * (1 - ρ)^2)) := by
  have hseries := harmonic_hasSum_of_exponential_marking β ρ p₀ q₀
    hβ hp₀ hρ₁ hrelation
  exact capped_harmonic_drift_bias_explicit β v ρ p₀ q₀ p K
    hβ hv hρ₀ hρ₁ hp₀ hp hδ hseries

end IndirectMultipliers
