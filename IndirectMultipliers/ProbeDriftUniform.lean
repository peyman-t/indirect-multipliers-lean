import IndirectMultipliers.ProbeProcessBounds

/-! Uniform per-probe price discrepancy: the sharper `Δ/(1-ρ)` drift term. -/

namespace IndirectMultipliers.ProbeDriftUniform

open MeasureTheory
open IndirectMultipliers
open IndirectMultipliers.ProbeProcess
open IndirectMultipliers.ProbeProcessMoments
open IndirectMultipliers.ProbeProcessBounds

/-- Telescoping survival products under a uniform conditional mark-probability
error. Probe `j` is zero-based. -/
theorem survival_uniform_difference (β Δ ρ p₀ : ℝ) (p : ℕ → ℝ)
    (hβ : 0 ≤ β) (hΔ : 0 ≤ Δ) (hρ : 0 ≤ ρ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * Δ)
    (k : ℕ) :
    |survival p (k + 1) - p₀ ^ (k + 1)| ≤
      β * Δ * ((k : ℝ) + 1) * ρ ^ k := by
  induction k with
  | zero => simpa [survival] using hδ 0
  | succ k ih =>
      have hpk := hp (k + 1)
      have hp₀pow : p₀ ^ (k + 1) ≤ ρ ^ (k + 1) :=
        pow_le_pow_left₀ hp₀.1 hp₀.2 _
      have hrec : survival p (k + 2) - p₀ ^ (k + 2) =
          (survival p (k + 1) - p₀ ^ (k + 1)) * p (k + 1) +
            p₀ ^ (k + 1) * (p (k + 1) - p₀) := by
        simp only [survival, Finset.prod_range_succ, pow_succ]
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
            (β * Δ * ((k : ℝ) + 1) * ρ ^ k) * ρ := by
        exact (mul_le_mul_of_nonneg_right ih hpk.1).trans
          (mul_le_mul_of_nonneg_left hpk.2 (by positivity))
      have hterm₂ :
          p₀ ^ (k + 1) * |p (k + 1) - p₀| ≤
            ρ ^ (k + 1) * (β * Δ) := by
        exact (mul_le_mul_of_nonneg_right hp₀pow (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hδ (k + 1)) (pow_nonneg hρ _))
      calc
        |survival p (Nat.succ k + 1) - p₀ ^ (Nat.succ k + 1)| ≤
            (β * Δ * ((k : ℝ) + 1) * ρ ^ k) * ρ +
              ρ ^ (k + 1) * (β * Δ) := by
                convert htri.trans (add_le_add hterm₁ hterm₂) using 1
        _ = β * Δ * ((↑(Nat.succ k) : ℝ) + 1) * ρ ^ (Nat.succ k) := by
          rw [pow_succ]
          push_cast
          ring

def uniformSeries (ρ : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ρ ^ j

theorem uniformSeries_le (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (K : ℕ) : uniformSeries ρ K ≤ 1 / (1 - ρ) := by
  have h := capped_probe_count_bound ρ (fun _ => ρ) hρ₀ hρ₁
    (fun _ => ⟨hρ₀, le_rfl⟩) K
  have heq (j : ℕ) : survival (fun _ => ρ) j = ρ ^ j := by
    simp [survival]
  simpa [uniformSeries, heq] using h

theorem capped_harmonic_uniform_difference
    (β Δ ρ p₀ : ℝ) (p : ℕ → ℝ)
    (hβ : 0 < β) (hΔ : 0 ≤ Δ) (hρ : 0 ≤ ρ)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * Δ)
    (K : ℕ) :
    |cappedHarmonic β p K - stationaryHarmonic β p₀ K| ≤
      Δ * uniformSeries ρ K := by
  induction K with
  | zero => simp [cappedHarmonic, stationaryHarmonic, uniformSeries]
  | succ K ih =>
      have hden : 0 < β * ((K : ℝ) + 1) :=
        mul_pos hβ (by positivity)
      have hprod := survival_uniform_difference β Δ ρ p₀ p
        hβ.le hΔ hρ hp₀ hp hδ K
      have hterm :
          |survival p (K + 1) / (β * ((K : ℝ) + 1)) -
            p₀ ^ (K + 1) / (β * ((K : ℝ) + 1))| ≤
            Δ * ρ ^ K := by
        calc
          _ = |survival p (K + 1) - p₀ ^ (K + 1)| /
                (β * ((K : ℝ) + 1)) := by
                  rw [← sub_div, abs_div, abs_of_pos hden]
          _ ≤ (β * Δ * ((K : ℝ) + 1) * ρ ^ K) /
                (β * ((K : ℝ) + 1)) :=
                  div_le_div_of_nonneg_right hprod hden.le
          _ = Δ * ρ ^ K := by
                have hβne : β ≠ 0 := ne_of_gt hβ
                have hKne : (K : ℝ) + 1 ≠ 0 := by positivity
                field_simp
                ring
      calc
        |cappedHarmonic β p (K + 1) -
          stationaryHarmonic β p₀ (K + 1)| =
          |(cappedHarmonic β p K - stationaryHarmonic β p₀ K) +
            (survival p (K + 1) / (β * ((K : ℝ) + 1)) -
              p₀ ^ (K + 1) / (β * ((K : ℝ) + 1)))| := by
                simp only [cappedHarmonic, stationaryHarmonic,
                  Finset.sum_range_succ]
                ring_nf
        _ ≤ |cappedHarmonic β p K - stationaryHarmonic β p₀ K| +
            |survival p (K + 1) / (β * ((K : ℝ) + 1)) -
              p₀ ^ (K + 1) / (β * ((K : ℝ) + 1))| := abs_add_le _ _
        _ ≤ Δ * uniformSeries ρ K + Δ * ρ ^ K := add_le_add ih hterm
        _ = Δ * uniformSeries ρ (K + 1) := by
          simp [uniformSeries, Finset.sum_range_succ]
          ring

theorem capped_harmonic_uniform_bias
    (β Δ ρ p₀ q₀ : ℝ) (p : ℕ → ℝ) (K : ℕ)
    (hβ : 0 < β) (hΔ : 0 ≤ Δ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * Δ)
    (hrelation : p₀ = 1 - Real.exp (-β * q₀)) :
    |cappedHarmonic β p K - q₀| ≤
      ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) +
        Δ / (1 - ρ) := by
  have hfinite := capped_harmonic_uniform_difference β Δ ρ p₀ p
    hβ hΔ hρ₀ hp₀ hp hδ K
  have hseries := uniformSeries_le ρ hρ₀ hρ₁ K
  have hscaled : Δ * uniformSeries ρ K ≤ Δ / (1 - ρ) := by
    have := mul_le_mul_of_nonneg_left hseries hΔ
    simpa [mul_div_assoc] using this
  have htrunc := stationary_harmonic_truncation β p₀ ρ q₀ K
    hβ hp₀.1 hp₀.2 hρ₁
    (harmonic_hasSum_of_exponential_marking β ρ p₀ q₀
      hβ hp₀ hρ₁ hrelation)
  calc
    |cappedHarmonic β p K - q₀| =
        |(cappedHarmonic β p K - stationaryHarmonic β p₀ K) +
          (stationaryHarmonic β p₀ K - q₀)| := by ring_nf
    _ ≤ |cappedHarmonic β p K - stationaryHarmonic β p₀ K| +
          |stationaryHarmonic β p₀ K - q₀| := abs_add_le _ _
    _ ≤ Δ * uniformSeries ρ K +
          ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) :=
      add_le_add hfinite htrunc
    _ ≤ Δ / (1 - ρ) +
          ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) :=
      add_le_add_right hscaled _
    _ = ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) +
          Δ / (1 - ρ) := by ring

private theorem exp_difference_le_of_le_nonpos (x y : ℝ)
    (hxy : x ≤ y) (hy : y ≤ 0) :
    Real.exp y - Real.exp x ≤ y - x := by
  have htan := Real.add_one_le_exp (x - y)
  have hmul : ((x - y) + 1) * Real.exp y ≤ Real.exp x := by
    calc
      _ ≤ Real.exp (x - y) * Real.exp y :=
        mul_le_mul_of_nonneg_right htan (Real.exp_pos y).le
      _ = Real.exp x := by
        rw [← Real.exp_add]
        congr 1
        ring
  have he : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
  have hprod := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hxy)
  nlinarith

/-- The binary mark probability is `β`-Lipschitz on nonnegative prices. -/
theorem mark_probability_lipschitz (β q q₀ : ℝ)
    (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq₀ : 0 ≤ q₀) :
    |(1 - Real.exp (-β * q)) - (1 - Real.exp (-β * q₀))| ≤
      β * |q - q₀| := by
  have hqneg : -β * q ≤ 0 := by nlinarith [mul_nonneg hβ hq]
  have hq₀neg : -β * q₀ ≤ 0 := by nlinarith [mul_nonneg hβ hq₀]
  have hexp (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
      |Real.exp x - Real.exp y| ≤ |x - y| := by
    rcases le_total x y with hxy | hyx
    · have hmono : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
      calc
        |Real.exp x - Real.exp y| = Real.exp y - Real.exp x := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
        _ ≤ y - x := exp_difference_le_of_le_nonpos x y hxy hy
        _ = |x - y| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    · have hmono : Real.exp y ≤ Real.exp x := Real.exp_le_exp.mpr hyx
      calc
        |Real.exp x - Real.exp y| = Real.exp x - Real.exp y :=
          abs_of_nonneg (sub_nonneg.mpr hmono)
        _ ≤ x - y := exp_difference_le_of_le_nonpos y x hyx hx
        _ = |x - y| := (abs_of_nonneg (sub_nonneg.mpr hyx)).symm
  have h := hexp (-β * q) (-β * q₀) hqneg hq₀neg
  have hleft :
      (1 - Real.exp (-β * q)) - (1 - Real.exp (-β * q₀)) =
        -(Real.exp (-β * q) - Real.exp (-β * q₀)) := by ring
  rw [hleft, abs_neg] 
  calc
    |Real.exp (-β * q) - Real.exp (-β * q₀)| ≤
        |(-β * q) - (-β * q₀)| := h
    _ = β * |q - q₀| := by
      rw [show (-β * q) - (-β * q₀) = -β * (q - q₀) by ring,
        abs_mul, abs_neg, abs_of_nonneg hβ]

/-- A uniform conditional price discrepancy supplies the mark-probability
premise used by `process_uniform_bias`. -/
theorem price_discrepancy_implies_hazard
    (β Δ q₀ : ℝ) (q : ℕ → ℝ)
    (hβ : 0 ≤ β) (hq₀ : 0 ≤ q₀)
    (hq : ∀ j, 0 ≤ q j)
    (herror : ∀ j, |q j - q₀| ≤ Δ) :
    ∀ j, |(1 - Real.exp (-β * q j)) -
      (1 - Real.exp (-β * q₀))| ≤ β * Δ := by
  intro j
  exact (mark_probability_lipschitz β (q j) q₀ hβ (hq j) hq₀).trans
    (mul_le_mul_of_nonneg_left (herror j) hβ)

/-- Actual conditional sequential probes, interpreted through their survival
law, obey the uniform-discrepancy bias bound. -/
theorem process_uniform_bias {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (mark : ℕ → Ω → Bool) (hmark : ∀ j, Measurable (mark j))
    (p : ℕ → ℝ)
    (hcond : ∀ k, 0 < μ.real (prefixMarks mark k) →
      conditionalMarkProbability μ mark k = p k)
    (β Δ ρ p₀ q₀ : ℝ) (K : ℕ)
    (hβ : 0 < β) (hΔ : 0 ≤ Δ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hp₀ : 0 ≤ p₀ ∧ p₀ ≤ ρ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ ρ)
    (hδ : ∀ j, |p j - p₀| ≤ β * Δ)
    (hrelation : p₀ = 1 - Real.exp (-β * q₀)) :
    |(∫ ω, processDecoder β mark K ω ∂μ) - q₀| ≤
      ρ ^ (K + 1) / (β * ((K : ℝ) + 1) * (1 - ρ)) +
        Δ / (1 - ρ) := by
  rw [process_decoder_mean μ mark hmark p hcond β hβ K]
  exact capped_harmonic_uniform_bias β Δ ρ p₀ q₀ p K
    hβ hΔ hρ₀ hρ₁ hp₀ hp hδ hrelation

end IndirectMultipliers.ProbeDriftUniform
