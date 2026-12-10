import IndirectMultipliers.ConvergenceClosed
import IndirectMultipliers.FeedbackAsymptotic
import IndirectMultipliers.BinaryOracleBudget

/-! Finite accuracy and payload bounds after inserting the binary oracle
constants into the closed saddle-gap inequality. -/

namespace IndirectMultipliers.BinaryGapAccuracy

open IndirectMultipliers.FeedbackAsymptotic

noncomputable def noiseBudget (d : ℕ) (β : ℝ) : ℝ :=
  (d : ℝ) * Real.pi ^ 2 / (6 * β ^ 2)

noncomputable def rateCoefficient (d : ℕ) (D G β ρ : ℝ) : ℝ :=
  D * (G + Real.sqrt (noiseBudget d β) +
    Real.sqrt (d : ℝ) / (β * (1 - ρ)))

theorem rateCoefficient_nonneg {d : ℕ} {D G β ρ : ℝ}
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hβ : 0 < β) (hρ : ρ < 1) :
    0 ≤ rateCoefficient d D G β ρ := by
  have hden : 0 < β * (1 - ρ) := mul_pos hβ (sub_pos.mpr hρ)
  unfold rateCoefficient
  positivity

/-- The closed convergence inequality with the paper's geometric cap is
bounded by an explicit constant divided by `√T`. -/
theorem closed_gap_rate {T d : ℕ} (hT : 0 < T)
    (D G β ρ gap : ℝ)
    (hD : 0 < D) (hG : 0 < G) (hβ : 0 < β)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hgap : gap ≤
      D ^ 2 / (2 * (D / (G * Real.sqrt (T : ℝ))) * (T : ℝ)) +
      (D / (G * Real.sqrt (T : ℝ))) * G ^ 2 / 2 +
      D * Real.sqrt (noiseBudget d β / (T : ℝ)) +
      D * Real.sqrt (d : ℝ) *
        (ρ ^ (logarithmicCap ρ (T : ℝ) + 1) /
          (β * ((logarithmicCap ρ (T : ℝ) : ℝ) + 1) * (1 - ρ)))) :
    gap ≤ rateCoefficient d D G β ρ / Real.sqrt (T : ℝ) := by
  have hTone : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast hT
  let S := Real.sqrt (T : ℝ)
  have hSpos : 0 < S := Real.sqrt_pos.2 hTpos
  have hSsq : S ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
  have hVnonneg : 0 ≤ noiseBudget d β := by
    unfold noiseBudget
    positivity
  have hcore :
      D ^ 2 / (2 * (D / (G * S)) * (T : ℝ)) +
      (D / (G * S)) * G ^ 2 / 2 = D * G / S := by
    rw [← hSsq]
    field_simp
    ring
  have hnoise : Real.sqrt (noiseBudget d β / (T : ℝ)) =
      Real.sqrt (noiseBudget d β) / S :=
    Real.sqrt_div hVnonneg _
  have hcap := logarithmicCap_bias_factor β ρ (T : ℝ)
    hβ hρ₀ hρ₁ hTone
  have hcoef : 0 ≤ D * Real.sqrt (d : ℝ) :=
    mul_nonneg hD.le (Real.sqrt_nonneg _)
  have hcap' := mul_le_mul_of_nonneg_left hcap hcoef
  have hbound : gap ≤
      D * G / S + D * (Real.sqrt (noiseBudget d β) / S) +
        D * Real.sqrt (d : ℝ) *
          (1 / (β * (1 - ρ) * S)) := by
    calc
      gap ≤ D ^ 2 / (2 * (D / (G * S)) * (T : ℝ)) +
          (D / (G * S)) * G ^ 2 / 2 +
          D * Real.sqrt (noiseBudget d β / (T : ℝ)) +
          D * Real.sqrt (d : ℝ) *
            (ρ ^ (logarithmicCap ρ (T : ℝ) + 1) /
              (β * ((logarithmicCap ρ (T : ℝ) : ℝ) + 1) * (1 - ρ))) := hgap
      _ ≤ D * G / S + D * (Real.sqrt (noiseBudget d β) / S) +
          D * Real.sqrt (d : ℝ) * (1 / (β * (1 - ρ) * S)) := by
            rw [hnoise]
            linarith [hcore, hcap']
  calc
    gap ≤ D * G / S + D * (Real.sqrt (noiseBudget d β) / S) +
        D * Real.sqrt (d : ℝ) * (1 / (β * (1 - ρ) * S)) := hbound
    _ = rateCoefficient d D G β ρ / S := by
      unfold rateCoefficient
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- An explicit `ε` horizon and logarithmic cap, with finite expected and
worst-case received-bit bounds. `hgap` is the conclusion supplied by
`ConvergenceClosed.expected_restricted_gap_bound_of_fderiv` after the oracle
moment and bias theorems have been instantiated. -/
theorem accuracy_with_payload {d : ℕ}
    (D G β ρ ε gap : ℝ)
    (hD : 0 < D) (hG : 0 < G) (hβ : 0 < β)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1)
    (B : Fin (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε) →
      Fin d → ℝ)
    (hB : ∀ t i, B t i ≤ Real.exp 1)
    (n : Fin (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε) →
      Fin d → ℕ)
    (hgap : gap ≤
      D ^ 2 / (2 * (D / (G * Real.sqrt
        (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε : ℝ))) *
        (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε : ℝ)) +
      (D / (G * Real.sqrt
        (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε : ℝ))) *
        G ^ 2 / 2 +
      D * Real.sqrt (noiseBudget d β /
        (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε : ℝ)) +
      D * Real.sqrt (d : ℝ) *
        (ρ ^ (logarithmicCap ρ
          (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε : ℝ) + 1) /
          (β * ((logarithmicCap ρ
            (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε : ℝ) : ℝ)
            + 1) * (1 - ρ)))) :
    gap ≤ ε ∧
      (∑ t, ∑ i, B t i) ≤ Real.exp 1 * (d : ℝ) *
        (rateCoefficient d D G β ρ ^ 2 / ε ^ 2 + 2) ∧
      (∑ t, ∑ i,
        cappedProbeCount
          (logarithmicCap ρ
            (accuracyIterations (rateCoefficient d D G β ρ ^ 2) ε : ℝ))
          (n t i)) ≤
        (d : ℝ) *
          (rateCoefficient d D G β ρ ^ 2 / ε ^ 2 + 2) *
          ((Real.log (rateCoefficient d D G β ρ ^ 2 + 2) +
            2 * Real.log (1 / ε)) / (2 * |Real.log ρ|) + 2) := by
  let A := rateCoefficient d D G β ρ
  let T := accuracyIterations (A ^ 2) ε
  have hT : 0 < T := by simp [T, accuracyIterations]
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast hT
  have hSpos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTpos
  have hA : 0 ≤ A := rateCoefficient_nonneg hD.le hG.le hβ hρ₁
  have hrate : gap ≤ A / Real.sqrt (T : ℝ) :=
    closed_gap_rate hT D G β ρ gap hD hG hβ hρ₀ hρ₁ hgap
  have hTlo : A ^ 2 / ε ^ 2 ≤ (T : ℝ) :=
    (accuracyIterations_bounds (A ^ 2) ε (sq_nonneg A) hε₀).1
  have hsq : A ^ 2 ≤ ε ^ 2 * (T : ℝ) := by
    simpa only [mul_comm] using
      (div_le_iff₀ (sq_pos_of_pos hε₀)).mp hTlo
  have hAε : A ≤ ε * Real.sqrt (T : ℝ) := by
    have hεS : 0 ≤ ε * Real.sqrt (T : ℝ) := by positivity
    have hsq' : A ^ 2 ≤ (ε * Real.sqrt (T : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hTpos.le]
      exact hsq
    nlinarith
  have hεgap : gap ≤ ε := hrate.trans ((div_le_iff₀ hSpos).2 hAε)
  refine ⟨hεgap, ?_, ?_⟩
  · exact accuracy_expected_payload (A ^ 2) ε (sq_nonneg A) hε₀ B hB
  · exact accuracy_worst_payload_log (A ^ 2) ε ρ
      (sq_nonneg A) hε₀ hε₁ hρ₀ hρ₁ n

end IndirectMultipliers.BinaryGapAccuracy
